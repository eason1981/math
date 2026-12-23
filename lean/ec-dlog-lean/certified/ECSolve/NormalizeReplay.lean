import ECSolve.NormalizeDriver

/-!
# Iterative execution of the three search stages

Each loop carries two scalar fields and a list of the endpoints tested.
The result and the chronological log coincide with the prefix driver.
Counter bounds are independent of the unknown order.
-/

namespace ECSolve.Normalize.Replay
open ECIdentity.Search Driver

def loop {S : Type*} (step : ℕ → S → S) (start : S) : ℕ → S
  | 0 => start
  | n+1 => step n (loop step start n)

theorem shift {S : Type*} (step : ℕ → S → S) (start : S) (n : ℕ) :
    loop step start (n+1) = loop (fun k => step (k+1)) (step 0 start) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop,ih]; rfl

theorem fixed {S : Type*} (step : ℕ → S → S) (start : S) (h : ∀ k, step k start = start)
    (n : ℕ) : loop step start n = start := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop,ih,h]

abbrev Growing := Bool × ℕ × List ℕ
abbrev Cutting := ℕ × ℕ × List ℕ

def growStep (m : ℕ) (test : ℕ → Bool) (j : ℕ) (s : Growing) : Growing :=
  if s.1 then s
  else
    let u := min (2^j) m
    (test u,u,s.2.2 ++ [u])

def growth (m : ℕ) (test : ℕ → Bool) := loop (growStep m test) (false,0,[])

def bisectStep (test : ℕ → Bool) (_ : ℕ) (s : Cutting) : Cutting :=
  if s.1+1 < s.2.1 then
    let u := (s.1+s.2.1)/2
    let xs := s.2.2 ++ [u]
    if test u then (s.1,u,xs) else (u,s.2.1,xs)
  else s

def cut (test : ℕ → Bool) (b : ℕ) := loop (bisectStep test) (0,b,[])

def target (test : ℕ → Bool) (n r : ℕ) : List ℕ × Option ℕ :=
  if test r then
    let z := cut test r n
    (r :: z.2.2,some z.1)
  else ([r],none)

def run (m : ℕ) (order mark : ℕ → Bool) : Transcript :=
  let n := Nat.clog 2 m
  let g := growth m order (n+1)
  let b := cut order g.2.1 n
  let r := b.1+1
  let t := target mark n r
  ⟨g.2.2,b.2.2,r,t.1,t.2⟩

variable {H : ℕ → Prop} {m j n a b r i v : ℕ} {xs : List ℕ}

theorem growth_path (test : ℕ → Bool) (path : Grow H m j xs v) (fuel : xs.length ≤ n)
    (ok : ∀ u ∈ xs, test u = true ↔ H u) (s : ℕ) (ys : List ℕ) :
    loop (fun k => growStep m test (j+k)) (false,s,ys) n = (true,v,ys ++ xs) := by
  induction path generalizing n s ys with
  | @stop j hit =>
    cases n with
    | zero => simp at fuel
    | succ n =>
      have good := (ok _ List.mem_cons_self).mpr hit
      rw [shift, Nat.add_zero]
      simp only [growStep,Bool.false_eq_true,ite_false,good]
      exact fixed _ _ (by intro k; rfl) n
  | @more j xs v miss tail ih =>
    cases n with
    | zero => simp at fuel
    | succ n =>
      have bad := Bool.eq_false_iff.mpr (mt (ok _ List.mem_cons_self).mp miss)
      have rest := ih (Nat.le_of_succ_le_succ fuel) (fun u hu => ok _ (List.mem_cons_of_mem _ hu))
        (min (2^j) m) (ys ++ [min (2^j) m])
      rw [shift]
      have hs : growStep m test (j+0) (false,s,ys) =
          (false,min (2^j) m,ys ++ [min (2^j) m]) := by
        simp only [growStep,Bool.false_eq_true,ite_false,Nat.add_zero,bad]
      rw [hs]
      simpa only [Nat.add_assoc,Nat.add_comm 1,List.append_assoc,List.singleton_append] using rest

theorem cut_path (test : ℕ → Bool) (path : Bisect H a b xs i) (fuel : xs.length ≤ n)
    (ok : ∀ u ∈ xs, test u = true ↔ H u) (ys : List ℕ) :
    loop (bisectStep test) (a,b,ys) n = (i,i+1,ys ++ xs) := by
  induction path generalizing n ys with
  | @adjacent a =>
    rw [List.append_nil]
    exact fixed _ _ (fun _ => by simp [bisectStep]) _
  | @lower a b xs i wide hit tail ih =>
    cases n with
    | zero => simp at fuel
    | succ n =>
      have good := (ok _ List.mem_cons_self).mpr hit
      have rest := ih (Nat.le_of_succ_le_succ fuel) (fun u hu => ok _ (List.mem_cons_of_mem _ hu))
        (ys ++ [(a+b)/2])
      rw [shift]
      have hs : bisectStep test 0 (a,b,ys) = (a,(a+b)/2,ys ++ [(a+b)/2]) := by
        simp only [bisectStep,wide,ite_true,good]
      rw [hs]
      simpa only [List.append_assoc,List.singleton_append, show (fun k => bisectStep test (k+1)) = bisectStep test from rfl] using rest
  | @upper a b xs i wide miss tail ih =>
    cases n with
    | zero => simp at fuel
    | succ n =>
      have bad := mt (ok _ List.mem_cons_self).mp miss
      have rest := ih (Nat.le_of_succ_le_succ fuel) (fun u hu => ok _ (List.mem_cons_of_mem _ hu))
        (ys ++ [(a+b)/2])
      rw [shift]
      have hs : bisectStep test 0 (a,b,ys) = ((a+b)/2,b,ys ++ [(a+b)/2]) := by
        simp only [bisectStep,wide,ite_true,bad,Bool.false_eq_true,ite_false]
      rw [hs]
      simpa only [List.append_assoc,List.singleton_append, show (fun k => bisectStep test (k+1)) = bisectStep test from rfl] using rest

theorem target_path {A : Type*} [AddCommMonoid A] {w : ℕ → A} {z : Option ℕ}
    (test : ℕ → Bool) (path : TargetStage w r xs z) (fuel : xs.length ≤ n+1)
    (ok : ∀ u ∈ xs, test u = true ↔ Initial w u) : target test n r = (xs,z) := by
  cases path with
  | absent miss =>
    rw [target,if_neg (mt (ok _ List.mem_cons_self).mp miss)]
  | present hit tail =>
    have good := (ok _ List.mem_cons_self).mpr hit
    have rest := cut_path test tail (Nat.le_of_succ_le_succ fuel)
      (fun u hu => ok _ (List.mem_cons_of_mem _ hu)) []
    rw [target,if_pos good,cut,rest]
    rfl

theorem growth_bound (test : ℕ → Bool) (m n : ℕ) :
    let s := growth m test n
    s.2.1 ≤ m ∧ s.2.2.length ≤ n ∧ ∀ u ∈ s.2.2, u ≤ m := by
  induction n with
  | zero => exact ⟨Nat.zero_le _,le_rfl,fun _ h => (List.not_mem_nil h).elim⟩
  | succ n ih =>
    change (growStep m test n (growth m test n)).2.1 ≤ m ∧ _
    dsimp only [growth,loop] at *
    rw [growStep]
    split
    · exact ⟨ih.1,ih.2.1.trans (Nat.le_succ _),ih.2.2⟩
    refine ⟨min_le_right _ _,?_,?_⟩
    · simp only [List.length_append,List.length_singleton]
      exact Nat.succ_le_succ ih.2.1
    intro u h
    rcases List.mem_append.mp h with h | h
    · exact ih.2.2 u h
    rw [List.mem_singleton.mp h]
    exact min_le_right _ _

theorem cut_bound (test : ℕ → Bool) (b n : ℕ) :
    let s := cut test b n
    s.1 ≤ b ∧ s.2.1 ≤ b ∧ s.2.2.length ≤ n ∧ ∀ u ∈ s.2.2, u ≤ b := by
  induction n with
  | zero => exact ⟨Nat.zero_le _,le_rfl,le_rfl,fun _ h => (List.not_mem_nil h).elim⟩
  | succ n ih =>
    dsimp only [cut,loop] at *
    rw [bisectStep]
    split
    · have hm : ((cut test b n).1 + (cut test b n).2.1)/2 ≤ b := by
        have t := ih.1
        have u := ih.2.1
        unfold cut
        omega
      have hs (u : ℕ) (hu : u ∈ (cut test b n).2.2 ++ [((cut test b n).1 +
          (cut test b n).2.1)/2]) : u ≤ b := by
        rcases List.mem_append.mp hu with h | h
        · exact ih.2.2.2 u h
        rw [List.mem_singleton.mp h]
        exact hm
      dsimp only
      split
      · exact ⟨ih.1,hm,by simpa only [List.length_append,List.length_singleton]
          using Nat.succ_le_succ ih.2.2.1, hs⟩
      · exact ⟨hm,ih.2.1,by simpa only [List.length_append,List.length_singleton]
          using Nat.succ_le_succ ih.2.2.1, hs⟩
    exact ⟨ih.1,ih.2.1,ih.2.2.1.trans (Nat.le_succ _),ih.2.2.2⟩

section Compare

variable {K : Type*} [AddCommGroup K] [DecidableEq K] {G : Type*} [AddGroup G]
    {P Q : G} {w₀ w : ℕ → K} {f : Prefixes K} {t : Transcript}

def orderFn (m : ℕ) (f : Prefixes K) (u : ℕ) :=
  orderTest (f.base 1) (f.base (min u m + 1))

def markFn (m : ℕ) (f : Prefixes K) (u : ℕ) :=
  markTest (f.mark (min u m))

theorem agrees (h : Correct f m w₀ w) (tr : Trace w₀ w m t) (c : Certified P Q m t)
    (bound : t.period ≤ m) :
    run m (orderFn m f) (markFn m f) = t := by
  have oa (u : ℕ) (hu : u ≤ m) : orderFn m f u = true ↔ Positive w₀ u := by
    rw [orderFn,min_eq_left hu]
    exact h.order_test hu
  have ma (u : ℕ) (hu : u ≤ m) : markFn m f u = true ↔ Initial w u := by
    rw [markFn,min_eq_left hu]
    exact h.mark_test hu
  have ht := Nat.clog_mono_right 2 bound
  obtain ⟨v,i,g,b,hi⟩ := tr.1
  have eg : growth m (orderFn m f) (Nat.clog 2 m+1) = (true,v,t.growth) := by
    simpa only [growth,Nat.zero_add,List.nil_append] using
      growth_path (orderFn m f) g (n := Nat.clog 2 m+1) (by rw [c.growthLength]; omega)
        (fun u hu => oa u (c.growthBound u hu)) 0 []
  have eb : cut (orderFn m f) v (Nat.clog 2 m) = (i,i+1,t.refinement) :=
    cut_path _ b (c.refinementLength.trans ht)
      (fun u hu => oa u (c.refinementBound u hu)) []
  have et := target_path (markFn m f) tr.2 (c.targetLength.trans (Nat.succ_le_succ ht))
    (fun u hu => ma u ((c.targetBound u hu).trans bound))
  simp only [run,eg,eb,← hi,et]

theorem driver (h : Correct f m w₀ w) (e : Executed P Q m w₀ w (f.run m)) :
    let t := run m (orderFn m f) (markFn m f)
    (t,calls t) = f.run m := by
  dsimp only
  rw [agrees h e.trace e.certified e.period_le,← e.log]

end Compare
end ECSolve.Normalize.Replay
