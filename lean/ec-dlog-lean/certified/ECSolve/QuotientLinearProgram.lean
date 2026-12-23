/-
Adapted from Kaiyi Zhang’s binary-dlog project, kzoacn/math commit
c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d.
BinaryPT.FitColumn, BinaryPT.FitStep, BinaryPT.FitBound, BinaryPT.FitKernel and the normalization routine in BinaryPT.Fit.

MIT License

Copyright (c) 2026 Kaiyi Zhang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import ECSolve.QuotientLinear
import ECSolve.QuotientLinearLists
import ECSolve.PrimaryField

namespace ECSolve.TraceCRT

/-!
# Explicit columns for elimination over a field

The code of a column contains its stored index and value pairs in order.
A read is a first-match lookup, with zero as its default. Matrix rows are
materialized by evaluating a uniform entry program on enumerated indices.
-/

namespace BinaryPT

open ECSolve.QuotientLinear.Eliminate ECSolve.QuotientLinear

instance {C K : Type} [Pack C] [Pack K] : Pack (Column C K) :=
  ⟨fun v => encode v.entries⟩

theorem encode_column {C K : Type} [Pack C] [Pack K] (v : Column C K) :
    encode v = encode v.entries := rfl

variable {I : Type} {X : I → Tree} {C K : I → Type}
    [∀ i, Pack (C i)] [∀ i, Pack (K i)]
    {cs : ∀ i, List (C i)} {v : ∀ i, Column (C i) (K i)}

theorem P.columnEntries (hv : P X v) : P X (fun i => (v i).entries) := hv

theorem P.saveColumn {r : ∀ i, C i → K i} (hcs : P X cs) (hr : PF X r) :
    P X (fun i => save (cs i) (r i)) := by
  change P X (fun i => (cs i).map (fun c => (c, r i c)))
  apply hcs.map
  intro J Y σ hs c _ hc
  exact hc.pair (hr hs hc)

section Matrix

variable {R : I → Type} [∀ i, Pack (R i)]
    {rs : ∀ i, List (R i)} {A : ∀ i, Matrix (R i) (C i) (K i)} {b : ∀ i, R i → K i}

theorem P.storeMatrix (hA : PF₂ X (fun i j u => A i j u)) (hrs : P X rs) (hcs : P X cs) :
    P X (fun i => Cached.store (A i) (cs i) (rs i)) := by
  unfold Cached.store
  apply hrs.map
  intro J Y σ hs r _ hr
  apply (hcs.pull hs).saveColumn
  intro L Z τ ht c hc
  exact hA (hs.trans ht) (hr.pull ht) hc

theorem PField.augment [∀ i, Field (K i)] (hK : PField X K)
    (hA : PF₂ X (fun i j u => A i j u)) (hb : PF X b) :
    PF₂ X (fun i j u => ECSolve.QuotientLinear.Eliminate.augment (A i) (b i) j u) := by
  intro J Y σ hs j u hj hu
  apply hu.optionElim ((hK.pull hs).neg (hb hs hj))
  intro L Z τ ht c hc
  exact hA (hs.trans ht) (hj.pull ht) hc

end Matrix

namespace PField

variable [∀ i, Field (K i)] [∀ i, DecidableEq (C i)] [∀ i, FaithfulPack (C i)]

theorem readColumn (hK : PField X K) (hv : P X v) :
    PF X (fun i => (v i).read) := by
  intro J Y σ hs c hc
  exact ((hv.columnEntries.pull hs).lookup hc).getD (hK.zero.pull hs)

theorem single {c : ∀ i, C i} (hK : PField X K) (hc : P X c) :
    PF X (fun i => Pi.single (c i) (1 : K i) : ∀ i, C i → K i) := by
  intro J Y σ hs u hu
  refine ((hu.eq (hc.pull hs)).ite (hK.one.pull hs) (hK.zero.pull hs)).congr ?_
  intro j
  simp [Pi.single_apply]

theorem standard (hK : PField X K) (hcs : P X cs) :
    P X (fun i => ECSolve.QuotientLinear.Eliminate.standard (K i) (cs i)) := by
  unfold ECSolve.QuotientLinear.Eliminate.standard
  apply hcs.map
  intro J Y σ hs c _ hc
  exact (hcs.pull hs).saveColumn ((hK.pull hs).single hc)

end PField
end BinaryPT

/-!
# A cached elimination step

The dot product needs an enumeration without duplicates because it is a
finite type sum. The order of the candidate columns is preserved when
finding the first nonzero score.
-/

namespace BinaryPT.PField

open ECSolve.QuotientLinear.Eliminate ECSolve.QuotientLinear Matrix

variable {I : Type} {X : I → Tree} {C K : I → Type}
    [∀ i, Pack (C i)] [∀ i, Pack (K i)]
    [∀ i, Field (K i)] [∀ i, DecidableEq (C i)]
    {cs : ∀ i, List (C i)} {vs : ∀ i, List (Column (C i) (K i))}
    {r : ∀ i, C i → K i} {ws : ∀ i, List (Column (C i) (K i) × K i)}

section Dot

variable [∀ i, Fintype (C i)]

theorem dot {x : ∀ i, C i → K i} (hK : PField X K) (hcs : P X cs)
    (hn : ∀ i, (cs i).Nodup) (hc : ∀ i c, c ∈ cs i) (hr : PF X r) (hx : PF X x) :
    P X (fun i => r i ⬝ᵥ x i) := by
  have h : P X (fun i => (cs i).map (fun c => r i c * x i c)) := by
    apply hcs.map
    intro J Y σ hs c _ h
    exact hK.mulFn hs (hr hs h) (hx hs h)
  refine (h.sum_bounded hK.zero hK.addFn hK.bounded).congr ?_
  intro i
  have hu : (cs i).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun c => List.mem_toFinset.mpr (hc i c)
  rw [← List.sum_toFinset _ (hn i), hu]
  rfl

theorem cachedScores [∀ i, FaithfulPack (C i)] (hK : PField X K) (hcs : P X cs)
    (hn : ∀ i, (cs i).Nodup) (hc : ∀ i c, c ∈ cs i) (hr : PF X r) (hvs : P X vs) :
    P X (fun i => Cached.scores (r i) (vs i)) := by
  unfold Cached.scores
  apply hvs.map
  intro J Y σ hs v _ hv
  exact hv.pair ((hK.pull hs).dot (hcs.pull hs) (fun j => hn (σ j)) (fun j => hc (σ j))
    (hr.pull hs) ((hK.pull hs).readColumn hv))

end Dot

variable [∀ i, FaithfulPack (C i)]

theorem cachedPick [∀ i, DecidableEq (K i)] (hK : PField X K) (hws : P X ws) :
    PF X (fun i => Cached.pick (ws i)) := by
  have hp : P X (fun i => (ws i).find? (fun w => decide (w.2 ≠ 0))) := by
    apply hws.find?
    intro J Y σ hs w _ hw
    exact ((hK.pull hs).isZero hw.snd).bnot.congr fun _ => by simp
  intro J Y σ hs c hc
  unfold Cached.pick
  apply (hp.pull hs).optionCases
  · intro L Z τ ht hnone
    exact (hK.zero.pull (hs.trans ht)).congr fun k => by dsimp only; rw [hnone k]; rfl
  · intro L Z τ ht w hsome hw
    have h := hK.pull (hs.trans ht)
    refine (h.mul (h.inv hw.snd) (h.readColumn hw.fst (.self Z) (hc.pull ht))).congr ?_
    intro k
    dsimp only
    rw [hsome k]
    rfl

theorem cachedUpdate {u : ∀ i, Column (C i) (K i)}
    {w : ∀ i, Column (C i) (K i) × K i}
    (hK : PField X K) (hcs : P X cs) (hu : P X u) (hw : P X w) :
    P X (fun i => Cached.update (cs i) (u i) (w i)) := by
  unfold Cached.update
  apply hcs.saveColumn
  intro J Y σ hs c hc
  exact (hK.pull hs).sub (hK.readColumn hw.fst hs hc)
    (hK.mulFn hs (hw.snd.pull hs) (hK.readColumn hu hs hc))

theorem cachedStep [∀ i, Fintype (C i)] [∀ i, DecidableEq (K i)]
    {ds : ∀ i, List (C i)} (hK : PField X K) (hcs : P X cs) (hds : P X ds)
    (hn : ∀ i, (ds i).Nodup) (hc : ∀ i c, c ∈ ds i) (hr : PF X r) (hvs : P X vs) :
    P X (fun i => Cached.step (cs i) (r i) (vs i)) := by
  have hw := hK.cachedScores hds hn hc hr hvs
  have hu := hcs.saveColumn (r := fun i => Cached.pick (Cached.scores (r i) (vs i)))
    (hK.cachedPick hw)
  unfold Cached.step
  apply hw.map
  intro J Y σ hs w _ hw
  exact (hK.pull hs).cachedUpdate (hcs.pull hs) (hu.pull hs) hw

end BinaryPT.PField

/-!
# Width of every reachable kernel

The elimination updates one column for each old column, saving precisely
one value for each index. Both dimensions therefore stay fixed through
every suffix of the row fold, even when a pivot is missing.
-/

namespace BinaryPT

open ECSolve.QuotientLinear.Eliminate ECSolve.QuotientLinear

section Kernel

variable {C K : Type} [Field K] [DecidableEq K] [DecidableEq C] [Fintype C]

theorem cachedRun_foldr (cs : List C) (rs : List (Column C K)) :
    rs.foldr (fun r vs => Cached.step cs r.read vs) (standard K cs) = Cached.run cs rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.foldr_cons, ih, Cached.run]

theorem cachedRun_shape (cs : List C) (rs : List (Column C K)) :
    (Cached.run cs rs).length = cs.length ∧
    ∀ v ∈ Cached.run cs rs, v.entries.length = cs.length := by
  induction rs with
  | nil =>
    rw [Cached.run, standard]
    refine ⟨List.length_map _, ?_⟩
    intro v hv
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
    exact List.length_map _
  | cons r rs ih =>
    rw [Cached.run, Cached.step_eq, eliminate]
    refine ⟨(List.length_map _).trans ih.1, ?_⟩
    intro v hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact List.length_map _

end Kernel

variable {I : Type} {X : I → Tree} {C K : I → Type}
    [∀ i, Pack (C i)] [∀ i, Pack (K i)]
    [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (C i)]
    [∀ i, Fintype (C i)] {cs : ∀ i, List (C i)}

theorem PField.cachedRun_width (hK : PField X K) (hcs : P X cs)
    (hc : ∀ i c, c ∈ cs i) :
    ∃ k : ℕ, ∀ i (rs : List (Column (C i) (K i))),
      (encode (Cached.run (cs i) rs)).width ≤ ((X i).width + 2)^k := by
  have hC : Bounded X C := Bounded.of_small hcs.width fun i c => width_encode_of_mem (hc i c)
  obtain ⟨d, hd⟩ := (hC.prod hK.bounded).list hcs.length_small
  obtain ⟨k, hk⟩ := (hcs.length_small.mul ((Small.width X).cap d).succ).succ
  refine ⟨k, fun i rs => ?_⟩
  obtain ⟨hlen, hrow⟩ := cachedRun_shape (cs i) rs
  apply le_trans _ (hk i)
  change _ ≤ (cs i).length * (((X i).width + 2)^d + 1) + 1
  rw [← hlen]
  apply width_encode_list_le
  intro v hv
  exact hd i ⟨v.entries, (hrow v hv).le⟩

end BinaryPT

/-!
# Uniform elimination of stored rows

The right fold computes the exact suffix kernels of the original
elimination. Deduplication is local to finite-type sums. The original
column list, with its order and repetitions, determines the pivots.
-/

namespace BinaryPT

open ECSolve.QuotientLinear.Eliminate ECSolve.QuotientLinear

variable {I : Type} {X : I → Tree} {C K : I → Type}
    [∀ i, Pack (C i)] [∀ i, Pack (K i)]
    {cs : ∀ i, List (C i)}

theorem P.augmentCols (hcs : P X cs) :
    P X (fun i => Option.none :: (cs i).map Option.some) := by
  apply (P.none X C).cons
  apply hcs.map
  intro J Y σ _ c _ hc
  exact hc.some

namespace PField

variable [∀ i, Field (K i)] [∀ i, DecidableEq (C i)] [∀ i, FaithfulPack (C i)]
    [∀ i, DecidableEq (K i)] [∀ i, Fintype (C i)]

private theorem runStepFn (hK : PField X K) (hcs : P X cs) (hc : ∀ i c, c ∈ cs i) :
    PF₂ X (fun i (r : Column (C i) (K i)) vs => Cached.step (cs i) r.read vs) := by
  intro J Y σ hs r vs hr hvs
  exact (hK.pull hs).cachedStep (hcs.pull hs) (hcs.dedup.pull hs)
    (fun _ => List.nodup_dedup _) (fun j c => List.mem_dedup.mpr (hc (σ j) c))
    (r := fun j => (r j).read) ((hK.pull hs).readColumn hr) hvs

omit [∀ i, FaithfulPack (C i)] in
private theorem runFoldWidth {rows : ∀ i, List (Column (C i) (K i))}
    (hK : PField X K) (hcs : P X cs) (hc : ∀ i c, c ∈ cs i) :
    ∃ k : ℕ, ∀ i j, j ≤ (rows i).length →
      (encode (((rows i).drop j).foldr (fun r vs => Cached.step (cs i) r.read vs)
        (ECSolve.QuotientLinear.Eliminate.standard (K i) (cs i)))).width ≤ ((X i).width + 2)^k := by
  obtain ⟨d, hd⟩ := hK.cachedRun_width hcs hc
  refine ⟨d, fun i j _ => ?_⟩
  rw [cachedRun_foldr]
  exact hd i _

theorem cachedRun {rows : ∀ i, List (Column (C i) (K i))}
    (hK : PField X K) (hrows : P X rows) (hcs : P X cs) (hc : ∀ i c, c ∈ cs i) :
    P X (fun i => Cached.run (cs i) (rows i)) := by
  have h : P X (fun i => (rows i).foldr (fun r vs => Cached.step (cs i) r.read vs)
      (ECSolve.QuotientLinear.Eliminate.standard (K i) (cs i))) := by
    apply hrows.foldr (hK.standard hcs)
    · intro J Y σ hs r vs hr hvs
      exact runStepFn hK hcs hc hs hr hvs
    · exact runFoldWidth (rows := rows) hK hcs hc
  exact h.congr fun i => cachedRun_foldr (cs i) (rows i)

variable {R : I → Type} [∀ i, Pack (R i)]
    {rs : ∀ i, List (R i)} {A : ∀ i, Matrix (R i) (C i) (K i)} {b : ∀ i, R i → K i}

theorem cachedKernel (hK : PField X K) (hA : PF₂ X (fun i j u => A i j u))
    (hrs : P X rs) (hcs : P X cs) (hc : ∀ i c, c ∈ cs i) :
    P X (fun i => Cached.cachedKernel (A i) (cs i) (rs i)) :=
  hK.cachedRun (P.storeMatrix (A := A) hA hrs hcs) hcs hc

theorem augmentedKernel (hK : PField X K) (hA : PF₂ X (fun i j u => A i j u))
    (hb : PF X b) (hrs : P X rs) (hcs : P X cs) (hc : ∀ i c, c ∈ cs i) :
    P X (fun i => Cached.cachedKernel (ECSolve.QuotientLinear.Eliminate.augment (A i) (b i))
      (none :: (cs i).map some) (rs i)) :=
  hK.cachedKernel (A := fun i => ECSolve.QuotientLinear.Eliminate.augment (A i) (b i))
    (hK.augment (A := A) hA hb) hrs hcs.augmentCols (fun i => Cached.augmented_cover (hc i))

end PField
end BinaryPT

/-!
# Uniform programs for a particular solution and the consistency test

The program stores all coordinates in one vector. A caller may use the
whole table or choose an individual coordinate by its label.
-/

namespace BinaryPT.PField

open ECSolve.QuotientLinear.Eliminate ECSolve.QuotientLinear Matrix

variable {I : Type} {X : I → Tree} {C K : I → Type}
    [∀ i, Pack (C i)] [∀ i, Pack (K i)]
    [∀ i, Field (K i)] [∀ i, DecidableEq (C i)] [∀ i, FaithfulPack (C i)]
    {cs : ∀ i, List (C i)} {vs : ∀ i, List (Column (Option (C i)) (K i))}

variable [∀ i, DecidableEq (K i)] [∀ i, Fintype (C i)]

theorem cachedNormalize (hK : PField X K) (hcs : P X cs) (hvs : P X vs) :
    P X (fun i => Cached.particular (cs i) (vs i)) := by
  have hscores : P X (fun i =>
      Cached.scores (I := Option (C i)) (K := K i) (Pi.single none 1) (vs i)) := by
    unfold Cached.scores
    apply hvs.map
    intro J Y σ hs v _ hv
    refine (hv.pair ((hK.pull hs).readColumn hv (.self Y)
      (P.none Y (fun j => C (σ j))))).congr ?_
    intro j
    simp only [single_dotProduct, one_mul, id_eq]
  unfold Cached.particular
  apply hcs.saveColumn
  intro J Y σ hs c hc
  exact hK.cachedPick hscores hs hc.some

variable {R : I → Type} [∀ i, Pack (R i)] {rs : ∀ i, List (R i)}
    {M : ∀ i, R i → C i → K i} {b : ∀ i, R i → K i}

theorem linearResult (hK : PField X K) (hM : PF₂ X M)
    (hb : PF X b) (hrs : P X rs) (hcs : P X cs) (hc : ∀ i c, c ∈ cs i) :
    P X (fun i => result (M i) (b i) (rs i) (cs i)) :=
  hK.cachedNormalize hcs (hK.augmentedKernel (A := fun i => Matrix.of (M i)) hM hb hrs hcs hc)

theorem linearSolve (hK : PField X K) (hM : PF₂ X M)
    (hb : PF X b) (hrs : P X rs) (hcs : P X cs) (hc : ∀ i c, c ∈ cs i) :
    PF X (fun i => QuotientLinear.solve (M i) (b i) (rs i) (cs i)) :=
  hK.readColumn (hK.linearResult hM hb hrs hcs hc)

theorem linearCheck (hK : PField X K) (hM : PF₂ X M)
    (hb : PF X b) (hrs : P X rs) (hcs : P X cs) (hc : ∀ i c, c ∈ cs i) :
    P X (fun i => check (M i) (b i) (rs i) (cs i)) := by
  have hx : PF X (fun i => QuotientLinear.solve (M i) (b i) (rs i) (cs i)) :=
    fun {_ _ _} hs {_} h => hK.linearSolve hM hb hrs hcs hc hs h
  unfold check
  apply hrs.all
  intro J Y σ hs r _ hr
  have ha : PF Y (fun j => M (σ j) (r j)) := by
    intro L Z τ ht c h
    exact hM (hs.trans ht) (hr.pull ht) h
  have hdot := (hK.pull hs).dot (r := fun j => M (σ j) (r j))
    (x := fun j => QuotientLinear.solve (M (σ j)) (b (σ j)) (rs (σ j)) (cs (σ j)))
    (hcs.dedup.pull hs) (fun _ => List.nodup_dedup _)
    (fun j c => List.mem_dedup.mpr (hc (σ j) c)) @ha
    (fun {_ _ _} ht {_} h => hx (hs.trans ht) h)
  exact (hK.pull hs).eq hdot (hb hs hr)

end BinaryPT.PField
end ECSolve.TraceCRT
