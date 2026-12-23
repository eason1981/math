import ECSolve.NormalizePack
import ECSolve.PrimaryField

/-!
# Binary programs for long Weierstrass point arithmetic

These lemmas use the uniform binary arithmetic interface PField. Points
may be infinite, equal, opposite, or arbitrary finite inputs. Every branch
has an explicit test on its code or on a field operation.
-/

namespace ECSolve.Normalize.Bits
open ECSolve.TraceCRT.BinaryPT WeierstrassCurve WeierstrassCurve.Affine

section Formulas

variable {L : Type} [Field L] [Pack L] [DecidableEq L] {V : Affine L}

theorem neg_code (p : V.Point) :
    encode (-p) = if p = 0 then Tree.num 0
      else Tree.pair (encode (xCoord p)) (encode (V.negY (xCoord p) (yCoord p))) := by
  cases p with
  | zero => rfl
  | some x y h => rw [if_neg (Point.some_ne_zero h)]; rfl

theorem add_code (p q : V.Point) :
    encode (p+q) =
      let x := xCoord p
      let y := yCoord p
      let u := xCoord q
      let v := yCoord q
      let l := V.slope x u y v
      if p = 0 then encode q
      else if q = 0 then encode p
      else if x = u ∧ y = V.negY u v then Tree.num 0
      else Tree.pair (encode (V.addX x u l)) (encode (V.addY x u y l)) := by
  cases p with
  | zero =>
    dsimp only
    rw [← Point.zero_def,if_pos rfl,zero_add]
  | some x y h =>
    dsimp only
    rw [if_neg (Point.some_ne_zero h)]
    cases q with
    | zero => rw [← Point.zero_def,if_pos rfl,add_zero]
    | some u v k =>
      rw [if_neg (Point.some_ne_zero k)]
      simp only [xCoord,yCoord]
      by_cases he : x = u ∧ y = V.negY u v
      · rw [Point.add_of_Y_eq he.1 he.2, encode_zero]
        simp [he]
      · rw [Point.add_some he, encode_finite]
        simp only [he, and_false, if_false]

end Formulas

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
    {W : ∀ i, Affine (K i)} {p q : ∀ i, (W i).Point} {x y u v l : ∀ i, K i}

theorem negY (hf : PField X K) (hW : P X W) (hx : P X x) (hy : P X y) :
    P X (fun i => (W i).negY (x i) (y i)) :=
  hf.sub (hf.sub (hf.neg hy) (hf.mul (coefficients hW).fst hx)) (coefficients hW).snd.snd.fst

theorem addX (hf : PField X K) (hW : P X W) (hx : P X x) (hu : P X u) (hl : P X l) :
    P X (fun i => (W i).addX (x i) (u i) (l i)) :=
  hf.sub (hf.sub (hf.sub (hf.add (hf.pow hl (P.const X 2))
    (hf.mul (coefficients hW).fst hl)) (coefficients hW).snd.fst) hx) hu

theorem addY (hf : PField X K) (hW : P X W) (hx : P X x) (hu : P X u) (hy : P X y)
    (hl : P X l) : P X (fun i => (W i).addY (x i) (u i) (y i) (l i)) :=
  let ha := addX hf hW hx hu hl
  negY hf hW ha (hf.add (hf.mul hl (hf.sub ha hx)) hy)

variable [∀ i, DecidableEq (K i)]

theorem slope (hf : PField X K) (hW : P X W) (hx : P X x) (hu : P X u)
    (hy : P X y) (hv : P X v) :
    P X (fun i => (W i).slope (x i) (u i) (y i) (v i)) := by
  have h₂ : P X (fun i => (2 : K i)) :=
    (hf.natCast (P.const X 2)).congr fun _ => by simp
  have h₃ : P X (fun i => (3 : K i)) :=
    (hf.natCast (P.const X 3)).congr fun _ => by simp
  have c := coefficients hW
  have hn := hf.sub (hf.add (hf.add (hf.mul h₃ (hf.pow hx (P.const X 2)))
    (hf.mul (hf.mul h₂ c.snd.fst) hx)) c.snd.snd.snd.fst) (hf.mul c.fst hy)
  have hd := hf.sub hy (negY hf hW hx hy)
  exact (hf.eq hx hu).ite
    ((hf.eq hy (negY hf hW hu hv)).ite hf.zero (hf.div hn hd))
    (hf.div (hf.sub hy hv) (hf.sub hx hu))

theorem point_eq (hf : PField X K) (hp : P X p) (hq : P X q) :
    P X (fun i => decide (p i = q i)) := by
  have := hf.faithful
  exact hp.eq hq

theorem is_zero (hf : PField X K) (hp : P X p) :
    P X (fun i => decide (p i = 0)) :=
  point_eq hf hp (point_zero X W)

theorem readX (hf : PField X K) (hp : P X p) : P X (fun i => xCoord (p i)) := by
  apply (is_zero hf hp).boolCases
  · intro J Y σ s he
    exact (hf.zero.pull s).congr fun j => by rw [of_decide_eq_true (he j)]; rfl
  · intro J Y σ s he
    exact point_x (hp.pull s) (fun j => of_decide_eq_false (he j))

theorem readY (hf : PField X K) (hp : P X p) : P X (fun i => yCoord (p i)) := by
  apply (is_zero hf hp).boolCases
  · intro J Y σ s he
    exact (hf.zero.pull s).congr fun j => by rw [of_decide_eq_true (he j)]; rfl
  · intro J Y σ s he
    exact point_y (hp.pull s) (fun j => of_decide_eq_false (he j))

theorem point_neg (hf : PField X K) (hW : P X W) (hp : P X p) :
    P X (fun i => -p i) := by
  have hx := readX hf hp
  have hy := negY hf hW hx (readY hf hp)
  exact ((is_zero hf hp).ite (P.const X (Tree.num 0)) (hx.raw.treePair hy.raw)).of_encode
    fun i => (neg_code (p i)).symm

theorem point_add (hf : PField X K) (hW : P X W) (hp : P X p) (hq : P X q) :
    P X (fun i => p i + q i) := by
  have hx := readX hf hp
  have hy := readY hf hp
  have hu := readX hf hq
  have hv := readY hf hq
  have hl := slope hf hW hx hu hy hv
  have ha := addX hf hW hx hu hl
  have hb := addY hf hW hx hu hy hl
  have hz : P X (fun i => decide (xCoord (p i) = xCoord (q i) ∧
      yCoord (p i) = (W i).negY (xCoord (q i)) (yCoord (q i)))) :=
    ((hf.eq hx hu).band (hf.eq hy (negY hf hW hu hv))).congr fun _ => by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq]
  have pair := hz.ite (P.const X (Tree.num 0)) (ha.raw.treePair hb.raw)
  exact ((is_zero hf hp).ite hq.raw ((is_zero hf hq).ite hp.raw pair)).of_encode
    fun i => (add_code (p i) (q i)).symm

theorem point_negFn (hf : PField X K) (hW : P X W) :
    PF X (fun i (v : (W i).Point) => -v) :=
  fun {_ _ _} s {_} hp => point_neg (hf.pull s) (hW.pull s) hp

theorem point_addFn (hf : PField X K) (hW : P X W) :
    PF₂ X (fun i (v w : (W i).Point) => v+w) :=
  fun {_ _ _} s {_ _} hp hq => point_add (hf.pull s) (hW.pull s) hp hq

theorem point_nsmul {n : I → ℕ} (hf : PField X K) (hW : P X W) (hn : P X n) (hp : P X p) :
    P X (fun i => n i • p i) :=
  P.addMonoidNSMul (point_zero X W) (point_addFn hf hW) (point_bounded W hf.bounded) hn hp

theorem point_zsmul {n : I → ℤ} (hf : PField X K) (hW : P X W) (hn : P X n) (hp : P X p) :
    P X (fun i => n i • p i) :=
  P.addGroupZSMul (point_zero X W) (point_addFn hf hW) (point_negFn hf hW)
    (point_bounded W hf.bounded) hn hp

end ECSolve.Normalize.Bits
