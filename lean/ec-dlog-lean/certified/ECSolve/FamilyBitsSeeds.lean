import ECSolve.FamilySeeds
import ECSolve.PrimaryField

/-!
# Uniform binary programs for selecting nodal seeds

The arithmetic tests fold over the retained elements, and the outer
fold only discards or retains the next element of the given pool.
Both state encodings have a polynomial bound in the input width.
-/

namespace ECSolve.Family

open TraceCRT.BinaryPT

def seedTable {ι K : Type*} [DecidableEq ι] [Field K] [DecidableEq K]
    (order : List ι) (pool : List K) : ι → K :=
  assign (Sieve.scan pool).val (fun i => order.idxOf i)

theorem seedTable_ok {ι K : Type*} [DecidableEq ι] [Field K] [DecidableEq K]
    (o : ι) (order : List ι) (pool : List K) (ho : ∀ i, i ∈ order) (hn : pool.Nodup)
    (hl : 2*order.length + 4 ≤ pool.length) : Chart.Seeds (seedTable order pool) o := by
  apply scan_seeds o pool hn
  · exact fun i _ he => (List.idxOf_inj (ho i)).mp he
  intro i
  have := List.idxOf_lt_length_of_mem (ho i)
  omega

namespace Bits

private theorem test_fold {K : Type} [Field K] (x : K) (ys : List K) :
    ys.foldr (fun y t => (x-y)*(1-x*y)*t) (x*(x*x*x-1)*(x+1)) = (Sieve.test x ys).val := by
  induction ys with
  | nil => rfl
  | cons y ys ih => rw [List.foldr_cons,ih]; rfl

private theorem scan_fold {K : Type} [Field K] [DecidableEq K] (xs : List K) :
    xs.foldr (fun x ys => if (Sieve.test x ys).val ≠ 0 then x::ys else ys) [] =
      (Sieve.scan xs).val := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,ih]; rfl

private theorem index_fold {A : Type} [DecidableEq A] (x : A) (xs : List A) :
    xs.foldr (fun y j => if y = x then 0 else j+1) 0 = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldr_cons,ih]
    by_cases he : y = x
    · rw [he,if_pos rfl,List.idxOf_cons_self]
    rw [if_neg he,List.idxOf_cons_ne _ he]

variable {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)]

theorem index [∀ i, DecidableEq (A i)] [∀ i, FaithfulPack (A i)]
    {x : ∀ i, A i} {xs : ∀ i, List (A i)} (hx : P X x) (hs : P X xs) :
    P X (fun i => (xs i).idxOf (x i)) := by
  refine (hs.foldr (f := fun i y j => if y = x i then 0 else j+1) (P.const X 0)
    ?_ ?_).congr (fun _ => index_fold _ _)
  · intro J Y σ h y j hy hj
    exact (hy.eq (hx.pull h)).ite (P.const Y 0) hj.succ
  obtain ⟨k,hk⟩ := hs.length.width
  refine ⟨k,fun i j _ => le_trans ?_ (hk i)⟩
  rw [index_fold]
  apply Nat.succ_le_succ
  apply Nat.size_le_size
  exact List.idxOf_le_length.trans (by rw [List.length_drop]; exact Nat.sub_le _ _)

variable {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]

theorem test {x : ∀ i, K i} {ys : ∀ i, List (K i)}
    (hK : PField X K) (hx : P X x) (hy : P X ys) :
    P X (fun i => (Sieve.test (x i) (ys i)).val) := by
  have base := hK.mul (hK.mul hx (hK.sub (hK.mul (hK.mul hx hx) hx) hK.one)) (hK.add hx hK.one)
  refine (hy.foldr_bounded (f := fun i y t => (x i-y)*(1-x i*y)*t) base
    ?_ hK.bounded).congr (fun _ => test_fold _ _)
  intro J Y σ h y t hp ht
  have hf := hK.pull h
  have hz := hx.pull h
  exact hf.mul (hf.mul (hf.sub hz hp) (hf.sub hf.one (hf.mul hz hp))) ht

variable [∀ i, DecidableEq (K i)] {pool : ∀ i, List (K i)}

theorem scan (hK : PField X K) (hp : P X pool) :
    P X (fun i => (Sieve.scan (pool i)).val) := by
  refine (hp.foldr_of_width_le
    (f := fun _ x ys => if (Sieve.test x ys).val ≠ 0 then x::ys else ys)
    P.nil ?_ ?_).congr (fun _ => scan_fold _)
  · intro J Y σ h x ys hx hy
    have hf := hK.pull h
    have hh := hf.isZero (test hf hx hy)
    exact (hh.ite hy (hx.cons hy)).congr fun _ => by simp only [ne_eq,ite_not]
  intro i x ys
  split
  · rw [width_encode_cons]
  omega

theorem assign_seeds {slot : ∀ i, A i → ℕ}
    (hK : PField X K) (hp : P X pool) (hs : PF X slot) :
    PF X (fun i => assign (Sieve.scan (pool i)).val (slot i)) := by
  intro J Y σ h x hx
  exact (((scan hK hp).pull h).get? (hs h hx)).getD (hK.zero.pull h)

theorem seed_table [∀ i, DecidableEq (A i)] [∀ i, FaithfulPack (A i)]
    {order : ∀ i, List (A i)}
    (hK : PField X K) (hp : P X pool) (ho : P X order) :
    PF X (fun i => seedTable (order i) (pool i)) := by
  apply assign_seeds hK hp
  intro J Y σ h x hx
  exact index hx (ho.pull h)

theorem pick [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)] [∀ i, FaithfulPack (A i)]
    (hK : PField X K) (hp : P X pool)
    (ho : P X (fun i => (Finset.univ : Finset (A i)).sort (· ≤ ·))) :
    PF X (fun i => Family.pick (A i) (pool i)) :=
  seed_table hK hp ho

end Bits
end ECSolve.Family
