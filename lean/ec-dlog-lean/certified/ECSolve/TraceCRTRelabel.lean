/-
Adapted from the following BinaryPT modules in Kaiyi Zhang’s binary-dlog project.
Source tree kzoacn/math, commit c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d.
TapeRelabel, TapeStatement.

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

import ECSolve.TraceCRTTape
import ECSolve.TraceCRTBounds

namespace ECSolve.TraceCRT.BinaryPT

open Turing SingleTape StackVM

/-- The tape alphabet is a fixed finite set. Only two symbols are used
in the external representation. -/
theorem alphabet :
    Finite Column ∧ Function.Injective embed ∧ ∀ b, embed b ≠ default :=
  ⟨inferInstance,embed_injective,embed_ne_default⟩

/-- The machine must execute exactly j consecutive transitions for some
j within budget. Its next transition must be undefined. -/
def ComputesWithin {Λ : Type} [Inhabited Λ] (M : TM0.Machine Column Λ)
    (w v : Word) (time : ℕ) : Prop :=
  ∃ j ≤ time, ∃ q : Λ,
    (fun z : Option (TM0.Cfg Column Λ) => z.bind (TM0.step M))^[j]
      (some (TM0.init (w.map embed))) = some ⟨q,Tape.mk₁ (v.map embed)⟩ ∧
    TM0.step M ⟨q,Tape.mk₁ (v.map embed)⟩ = none

theorem ComputesWithin.mono {Λ : Type} [Inhabited Λ] {M : TM0.Machine Column Λ}
    {w v : Word} {b c : ℕ} (h : ComputesWithin M w v b) (hbc : b ≤ c) :
    ComputesWithin M w v c := by
  obtain ⟨j,hj,hq⟩ := h
  exact ⟨j,hj.trans hbc,hq⟩


def tape {a : ℕ} (w : List Bool) : Tape (Fin (a+3)) :=
  Tape.mk₁ (w.map fun b => if b then (2 : Fin (a+3)) else 1)

/-- Prepend one distinguished value to a finite decoding table. -/
private def prepend {A : Type} {n : ℕ} (x : A) (f : Fin n → A) : Fin (n+1) → A :=
  Fin.cases (motive := fun _ => A) x f

private theorem stateCodes {Q : Type} [Inhabited Q] (h : Finite Q) :
    ∃ (s : ℕ) (g : Q → Fin (s+1)) (d : Fin (s+1) → Q),
      g default = 0 ∧ ∀ q, d (g q) = q := by
  classical
  obtain ⟨s,⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp h
  let g : Q → Fin (s+1) := fun q => if q = default then 0 else (e q).succ
  refine ⟨s,g,prepend default e.symm,if_pos rfl,fun q => ?_⟩
  unfold g
  split
  next hq => exact hq.symm
  next => exact e.symm_apply_apply q

private theorem symbolCodes :
    ∃ (a : ℕ) (f : PointedMap Column (Fin (a+3))) (d : PointedMap (Fin (a+3)) Column),
      Function.RightInverse f d ∧ ∀ b, f (embed b) = if b then 2 else 1 := by
  obtain ⟨hf,hi,hb⟩ := BinaryPT.alphabet
  obtain ⟨a,⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp hf
  let code : Column → Fin (a+3) := fun c =>
    if c = default then 0 else if c = embed false then 1 else
    if c = embed true then 2 else (e c).succ.succ.succ
  let read := prepend default (prepend (embed false) (prepend (embed true) e.symm))
  refine ⟨a,⟨code,if_pos rfl⟩,⟨read,rfl⟩,fun c => ?_,fun b => ?_⟩
  · change read (code c) = c
    unfold code
    split_ifs with h₀ h₁ h₂
    · exact h₀.symm
    · exact h₁.symm
    · exact h₂.symm
    · exact e.symm_apply_apply c
  · change code (embed b) = _
    cases b <;> simp [code,hb,hi.eq_iff]

private theorem mapTape {a : ℕ} (f : PointedMap Column (Fin (a+3)))
    (hb : ∀ b, f (embed b) = if b then 2 else 1) (w : List Bool) :
    (Tape.mk₁ (w.map embed)).map f = tape w := by
  simp only [Tape.map_mk₁,List.map_map,Function.comp_def,hb,tape]

/-- Renaming commutes with the option-valued step, including at a halt. -/
private theorem mapStep {Q : Type} [Inhabited Q] {a s : ℕ}
    (M : TM0.Machine Column Q) (f : PointedMap Column (Fin (a+3)))
    (d : PointedMap (Fin (a+3)) Column) (g : Q → Fin (s+1)) (r : Fin (s+1) → Q)
    (hf : Function.RightInverse f d) (hg : ∀ q, r (g q) = q) :
    Function.Semiconj (Option.map (TM0.Cfg.map f g))
      (fun z => z.bind (TM0.step M)) (fun z => z.bind (TM0.step (M.map f d g r))) := by
  intro z
  cases z with
  | none => rfl
  | some c =>
    exact M.map_step f d g r (S := Set.univ) hf (fun q _ => hg q) c (Set.mem_univ _)

/-- A deterministic Mathlib single-tape machine with numbered symbols and
states. The blank is 0, the two binary symbols are 1 and 2, and execution
starts in state 0. The head is at the beginning of the output when halted. -/
def TapeWithin {a s : ℕ} (M : TM0.Machine (Fin (a+3)) (Fin (s+1)))
    (w out : List Bool) (time : ℕ) : Prop :=
  ∃ j ≤ time, ∃ q : Fin (s+1),
    (fun z : Option (TM0.Cfg (Fin (a+3)) (Fin (s+1))) =>
      z.bind (TM0.step M))^[j] (some ⟨0,tape w⟩) = some ⟨q,tape out⟩ ∧
    TM0.step M ⟨q,tape out⟩ = none

theorem TapeWithin.mono {a s : ℕ} {M : TM0.Machine (Fin (a+3)) (Fin (s+1))}
    {w v : Word} {b c : ℕ} (h : TapeWithin M w v b) (hbc : b ≤ c) :
    TapeWithin M w v c := by
  obtain ⟨j, hj, hq⟩ := h
  exact ⟨j, hj.trans hbc, hq⟩

/-- Replacing a finite type by its numbered table preserves each step. -/
theorem number_tape {Q : Type} [Inhabited Q] (hq : Finite Q) (M : TM0.Machine Column Q) :
    ∃ a s : ℕ, ∃ N : TM0.Machine (Fin (a+3)) (Fin (s+1)),
      ∀ {w v : Word} {b : ℕ}, ComputesWithin M w v b → TapeWithin N w v b := by
  obtain ⟨s, g, r, hzero, hg⟩ := stateCodes hq
  obtain ⟨a, f, d, hd, hb⟩ := symbolCodes
  have step := mapStep M f d g r hd hg
  refine ⟨a, s, M.map f d g r, ?_⟩
  rintro w v b ⟨j, hj, q, hr, hh⟩
  refine ⟨j, hj, g q, ?_, ?_⟩
  · have h := step.iterate_right j (some (TM0.init (w.map embed)))
    rw [hr] at h
    simp only [Option.map_some, TM0.init, TM0.Cfg.map, hzero, mapTape f hb] at h
    exact h.symm
  · have h := M.map_step f d g r (S := Set.univ) hd (fun q _ => hg q)
      ⟨q,Tape.mk₁ (v.map embed)⟩ (Set.mem_univ _)
    rw [hh] at h
    simp only [Option.map_none, TM0.Cfg.map, mapTape f hb] at h
    exact h.symm

theorem single_tape (m : StackVM.Machine) :
    ∃ a s : ℕ, ∃ M : TM0.Machine (Fin (a+3)) (Fin (s+1)),
      ∀ {w v : Word} {t : ℕ}, m.Runs (io w []) (io v []) t →
        TapeWithin M w v (3 * t * (w.length + t + 3)) := by
  obtain ⟨a, s, M, hm⟩ := number_tape (inferInstance : Finite (Control m)) (machine m)
  refine ⟨a, s, M, fun {_ _ _} hr => hm ?_⟩
  obtain ⟨j, hj, hs, hh⟩ := simulate_tight hr
  exact ⟨j, hj, .ready none, hs, hh⟩

variable {I : Type} {X : I → Tree} {q : I → ℕ}
  {A : I → Type} [∀ i, Pack (A i)] {v : ∀ i, A i}

theorem P.oneTape (h : P X v) :
    ∃ a s k : ℕ, ∃ M : TM0.Machine (Fin (a+3)) (Fin (s+1)), ∀ i,
      TapeWithin M (X i).bits (encode (v i)).bits (((X i).bits.length + 2)^k) := by
  obtain ⟨m, d, hm⟩ := h.stackMachine arithmetic
  obtain ⟨a, s, M, ht⟩ := single_tape m
  have hlen := (PolyBound.const 2).mul PolyBound.id
  obtain ⟨k, hk⟩ := ((PolyBound.const 3).mul (.cap d)).mul
    ((hlen.add (.cap d)).add (.const 3))
  refine ⟨a, s, k, M, fun i => (ht (hm i)).mono ?_⟩
  rw [Tree.bits_length]
  exact (hk _).trans (Nat.pow_le_pow_left (by omega) _)

/-- The explicit conversion time for the numbered single-tape machine. -/
def tapeTime (p a k n : ℕ) :=
  3 * scaledTime p a k n * (2 * n^p + scaledTime p a k n + 3)

theorem tapeTime_rate (p a k : ℕ) :
    ScaleRate (tapeTime p a k) (2 * max 1 (k : ℝ)) := by
  show ScaleRate (fun n => 3 * scaledTime p a k n * (2 * n^p + scaledTime p a k n + 3)) (2 * max 1 (k : ℝ))
  have h := scaledTime_rate p a k
  have hw := (ScaleRate.const 2 (by decide)).mul (ScaleRate.linear.pow p)
  have ht := ((ScaleRate.const 3 (by decide)).mul h).mul
    ((hw.add h).add (ScaleRate.const 3 (by decide)))
  have hpos : (0 : ℝ) ≤ max 1 (k : ℝ) := le_trans zero_le_one (le_max_left _ _)
  rw [two_mul]
  simpa only [mul_zero, zero_add, max_eq_left hpos, max_eq_right hpos] using ht

open Filter ECIdentity.Rate Real

/-- No padding or clock is supplied on the initial tape. The existential
machine has a single finite transition table for the entire input family.
The standard single-tape simulation doubles the logarithmic upper bound. -/
theorem P.oneTape_subexponential (hv : P (BinaryPT.scaled X q) v) (hq : P X q)
    (hw : Small (fun i => encode (q i)) (fun i => (X i).width)) :
    ∃ a s k : ℕ, ∃ M : TM0.Machine (Fin (a+3)) (Fin (s+1)), ∃ time : ℕ → ℕ,
      (∀ i, TapeWithin M (X i).bits (encode (v i)).bits (time (q i))) ∧
      Tendsto (fun u => log (time u) / lScale u) atTop (nhds (2 * max 1 (k : ℝ))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop,
        (time u : ℝ) ≤ exp ((2 * max 1 (k : ℝ) + ε) * lScale u)) := by
  obtain ⟨p, hp⟩ := hw.bitSpan_pow
  obtain ⟨m, b, k, hm⟩ := hv.scaled_machine hq
  obtain ⟨a, s, M, ht⟩ := single_tape m
  refine ⟨a, s, k, M, fun u => tapeTime p b k (BinaryPT.bitSpan u), ?_,
    (tapeTime_rate p b k).field, fun _ hε => (tapeTime_rate p b k).upper hε⟩
  intro i
  have hr := hm i [] []
  rw [List.append_nil, List.append_nil] at hr
  apply (ht hr).mono
  rw [Tree.bits_length]
  have htime : runCost (X i).width (BinaryPT.scaleBudget (q i)) b k ≤
      scaledTime p b k (BinaryPT.bitSpan (q i)) := by
    unfold scaledTime runCost BinaryPT.scaleBudget
    gcongr <;> exact hp i
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ htime)
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (hp i)) htime) le_rfl)

#print axioms single_tape
#print axioms P.oneTape
#print axioms P.oneTape_subexponential

end ECSolve.TraceCRT.BinaryPT
