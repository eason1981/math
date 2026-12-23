import ECSolve.JetCells
import Mathlib.Data.Nat.Log

/-!
# Quadratic lifting on finite coefficient lists

One Newton step for the root is followed by one step for the reciprocal
derivative at the new root. Both errors are squared in the sense of their
order of vanishing. The only division is by the derivative at the initial
fibre. This includes characteristic two.
-/

namespace ECSolve.Family.Newton

open PowerSeries ECSolve.Jet ECIdentity.Uniqueness

variable {K : Type*} [Field K] {k : ℕ}

private noncomputable def pair (L N : K⟦X⟧) (a : K) : ℕ → K⟦X⟧ × K⟦X⟧
  | 0 => (C a, C (2*a + constantCoeff L)⁻¹)
  | j+1 =>
    let (y,g) := pair L N a j
    let z := y - g * ((y+L)*y-N)
    (z, g * (2 - g * ((z+z)+L)))

private theorem step {R : Type*} [CommRing R] {L N Y f y g : R}
    (hy : Y^2+L*Y=N) (h : f ∣ y-Y) (hg : f ∣ 1-g*(2*Y+L)) :
    let z := y-g*((y+L)*y-N)
    f^2 ∣ z-Y ∧ f^2 ∣ 1-g*(2-g*((z+z)+L))*(2*Y+L) := by
  intro z
  have hd : f^2 ∣ z-Y := by
    rw [show z-Y = (y-Y)*((1-g*(2*Y+L))-g*(y-Y)) by
      unfold z
      rw [← hy]
      ring, sq]
    exact mul_dvd_mul h (dvd_sub hg (dvd_mul_of_dvd_right h _))
  refine ⟨hd,?_⟩
  rw [show 1-g*(2-g*((z+z)+L))*(2*Y+L) =
    (1-g*(2*Y+L))^2 + (2*g^2*(2*Y+L))*(z-Y) by ring]
  exact dvd_add (pow_dvd_pow_of_dvd hg 2) (dvd_mul_of_dvd_right hd _)

private theorem invariant {L N Y : K⟦X⟧} {a : K} (hy : Y^2+L*Y=N)
    (ha : constantCoeff Y = a) (hu : 2*a + constantCoeff L ≠ 0) (j : ℕ) :
    X^(2^j) ∣ (pair L N a j).1-Y ∧
    X^(2^j) ∣ 1-(pair L N a j).2*(2*Y+L) := by
  induction j with
  | zero =>
    rw [pair,pow_zero,pow_one]
    constructor <;> rw [X_dvd_iff] <;> simp [ha,map_ofNat,inv_mul_cancel₀ hu]
  | succ j ih =>
    rw [pair,pow_succ, pow_mul]
    exact step hy ih.1 ih.2

structure State (K : Type*) (k : ℕ) where
  y : Cell K k
  g : Cell K k

/-- The two registers after a prescribed number of rounds. -/
def rounds (l n : Cell K k) (a : K) : ℕ → State K k
  | 0 =>
    let c := l.reg.read 0
    ⟨Cell.lit k a, (Cell.lit k (2*a+c.val)⁻¹).charge (c.cost+14)⟩
  | j+1 =>
    let p := rounds l n a j
    let y := p.y.reg
    let g := p.g.reg
    let z := y.sub (g.mul (((y.add l.reg).mul y).sub n.reg))
    let d := g.mul ((Cell.lit k 2).sub (g.mul ((z.reg.add z.reg).add l.reg)))
    ⟨z.charge (p.y.cost+p.g.cost+18), d⟩

/-- Lift an initial root through coefficient k. -/
def solve (l n : Cell K k) (a : K) : Cell K k :=
  let p := rounds l n a (k.log2+1)
  p.y.charge (p.g.cost+l.cost+n.cost+16*(k.log2+1))

private theorem rep_rounds {l n : Cell K k} {L N : K⟦X⟧}
    (hl : l.Rep L) (hn : n.Rep N) (a : K) (j : ℕ) :
    (rounds l n a j).y.Rep (pair L N a j).1 ∧
    (rounds l n a j).g.Rep (pair L N a j).2 := by
  induction j with
  | zero =>
    simp only [rounds,pair,hl.reg.first]
    exact ⟨Cell.rep_lit _ _,(Cell.rep_lit _ _).charge _⟩
  | succ j ih =>
    have h₂ : (Cell.lit k (2:K)).Rep 2 := by simpa [map_ofNat] using Cell.rep_lit k (2:K)
    have hy := ih.1.reg
    have hg := ih.2.reg
    have hz := hy.sub (hg.mul (((hy.add hl.reg).mul hy).sub hn.reg))
    exact ⟨hz.charge _,hg.mul (h₂.sub (hg.mul ((hz.reg.add hz.reg).add hl.reg)))⟩

theorem solve_rep {l n : Cell K k} {L N Y : K⟦X⟧} {a : K}
    (hl : l.Rep L) (hn : n.Rep N) (hy : Y^2+L*Y=N)
    (ha : constantCoeff Y = a) (hu : 2*a + constantCoeff L ≠ 0) :
    (solve l n a).Rep Y := by
  refine ((rep_rounds hl hn a (k.log2+1)).1.charge _).congr ?_
  rw [← sub_eq_zero,← map_sub,cut,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  have hk : k+1 ≤ 2^(k.log2+1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  exact (pow_dvd_pow X hk).trans (invariant hy ha hu _).1

private theorem cost_rounds (l n : Cell K k) (a : K) (j : ℕ) :
    (rounds l n a j).y.cost + (rounds l n a j).g.cost ≤ (3+23*j) * rate k := by
  have hr := rate_base k
  induction j with
  | zero =>
    have hc := (Cell.bound_reg l).read (Nat.zero_le k)
    simp only [rounds,Cell.charge,Cell.lit]
    omega
  | succ j ih =>
    let p := rounds l n a j
    have hy := Cell.bound_reg p.y
    have hg := Cell.bound_reg p.g
    let z := p.y.reg.sub (p.g.reg.mul (((p.y.reg.add l.reg).mul p.y.reg).sub n.reg))
    have hz := hy.sub (hg.mul (((hy.add (Cell.bound_reg l)).mul hy).sub
      (Cell.bound_reg n)))
    have ht := Cell.bound_reg z
    have hd := hg.mul ((Cell.bound_lit k (2:K)).sub (hg.mul ((ht.add ht).add (Cell.bound_reg l))))
    let d := p.g.reg.mul ((Cell.lit k 2).sub (p.g.reg.mul ((z.reg.add z.reg).add l.reg)))
    change z.cost + (p.y.cost + p.g.cost + 18) + d.cost ≤ _
    change p.y.cost + p.g.cost ≤ _ at ih
    unfold Cell.Bound at hz hd
    change z.cost ≤ _ at hz
    change d.cost ≤ _ at hd
    rw [show 3+23*(j+1) = (3+23*j)+23 by omega,add_mul]
    omega

theorem solve_bound {l n : Cell K k} {u v : ℕ} (hl : l.Bound u) (hn : n.Bound v) (a : K) :
    (solve l n a).Bound (u+v+3+24*(k.log2+1)) := by
  have hr := Nat.mul_le_mul_right (k.log2+1) ((by decide : 16 ≤ 100).trans (rate_base k))
  have hh := cost_rounds l n a (k.log2+1)
  unfold Cell.Bound at hl hn ⊢
  simp only [solve,Cell.charge,add_mul,mul_assoc] at hh ⊢
  rw [mul_comm (rate k),add_mul] at hr
  omega

end ECSolve.Family.Newton
