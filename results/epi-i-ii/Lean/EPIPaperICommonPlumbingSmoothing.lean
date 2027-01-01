import EPIPaperICommonPlumbingLimits

/-! I, §7.1. Lift both prescribed branch parameters with product in the base DVR. -/

namespace EPI.FastChain.Plumbing
noncomputable section
set_option autoImplicit false
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K]
    {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A}
open PowerSeries

section
/-! I, §7.1. Separating the scalar and the two linear directions modulo the parameter. -/
variable {r : PowerSeries K →+* A} {f : A →+* SpecialChart K}

/-- A flat formal family will supply this cut using the stalk map to
the closed fibre and the computed identification of the two branches. -/
structure Cut (r : PowerSeries K →+* A) (f : A →+* SpecialChart K) : Prop where
  onto : Function.Surjective f
  kernel : ∀ a, f a = 0 ↔ r X ∣ a
  scalar : ∀ b : K, constantCoeff (nodeBranch K 0 (f (r (C b)))) = b

namespace Cut

theorem zero (d : Cut r f) : f (r X) = 0 := (d.kernel _).mpr dvd_rfl

theorem nonunit (d : Cut r f) : ¬ IsUnit (r X) := by
  intro v
  have h := (v.map f).map (nodeBranch K 0)
  rw [d.zero,map_zero] at h
  exact not_isUnit_zero h

theorem split (d : Cut r f) {x y : A} (u : f x = axis K 0) (v : f y = axis K 1)
    (s : A) : ∃ (k : K) (a b c : A), s = r (C k) + x*a + y*b + r X*c := by
  let k := constantCoeff (nodeBranch K 0 (f s))
  obtain ⟨a,b,e⟩ := remove_scalar (f (s - r (C k))) (by
    rw [map_sub,map_sub,map_sub,d.scalar,sub_self])
  obtain ⟨a,rfl⟩ := d.onto a
  obtain ⟨b,rfl⟩ := d.onto b
  obtain ⟨c,hc⟩ := (d.kernel (s - (r (C k) + x*a + y*b))).mp (by
    rw [← sub_sub,← sub_sub,map_sub,map_sub,e,map_mul,map_mul,u,v]
    abel)
  exact ⟨k,a,b,c,by rw [← hc];abel⟩

end Cut
end

section
/-! I, §7.1. Correct the two coordinates and one base coefficient at every order. -/
variable {r : PowerSeries K →+* A} {f : A →+* SpecialChart K}
variable {n : ℕ}

structure Approximation (r : PowerSeries K →+* A) (f : A →+* SpecialChart K) (n : ℕ) where
  u : A
  v : A
  c : PowerSeries K
  left : f u = axis K 0
  right : f v = axis K 1
  error : r X^(n+1) ∣ u*v-r c

theorem initial (d : Cut r f) : Nonempty (Approximation r f 0) := by
  obtain ⟨u,h⟩ := d.onto (axis K 0)
  obtain ⟨v,k⟩ := d.onto (axis K 1)
  refine ⟨⟨u,v,0,h,k,?_⟩⟩
  rw [zero_add,pow_one,← d.kernel,map_zero,sub_zero,map_mul,h,k,axes]

theorem improve (d : Cut r f) (s : Approximation r f n) :
    ∃ t : Approximation r f (n+1),
      r X^n ∣ t.u - s.u ∧ r X^n ∣ t.v - s.v ∧ X^n ∣ t.c - s.c := by
  obtain ⟨z,h⟩ := s.error
  obtain ⟨k,a,b,c,e⟩ := d.split s.left s.right z
  refine ⟨⟨s.u - r X^(n+1)*b,s.v - r X^(n+1)*a,s.c + X^(n+1)*C k,
    ?_,?_,?_⟩,?_,?_,?_⟩
  · rw [map_sub,map_mul,map_pow,s.left,d.zero,zero_pow (Nat.succ_ne_zero _),zero_mul,sub_zero]
  · rw [map_sub,map_mul,map_pow,s.right,d.zero,zero_pow (Nat.succ_ne_zero _),zero_mul,sub_zero]
  · refine ⟨c + r X^n * b * a,?_⟩
    rw [e] at h
    rw [map_add,map_mul,map_pow]
    linear_combination h
  · simp only [sub_sub_cancel_left,dvd_neg,pow_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · simp only [sub_sub_cancel_left,dvd_neg,pow_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  simp only [add_sub_cancel_left,pow_succ]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
end

section
/-! I, §7.1. Pass the corrected sequences and their product to the limit. -/
variable {r : PowerSeries K →+* A} {f : A →+* SpecialChart K}
variable (d : Cut r f)

def series (d : Cut r f) : ∀ n, Approximation r f n
  | 0 => (initial d).some
  | n+1 => (improve d (series d n)).choose

theorem series_step (n : ℕ) :
    r X^n ∣ (series d (n+1)).u - (series d n).u ∧
    r X^n ∣ (series d (n+1)).v - (series d n).v ∧
    X^n ∣ (series d (n+1)).c - (series d n).c :=
  (improve d (series d n)).choose_spec

theorem base_limit : ∃ c : PowerSeries K, ∀ n, X^n ∣ (series d n).c - c := by
  obtain ⟨c,h⟩ := limit_at (f:=fun n => (series d n).c)
    (I:=Ideal.span {(X : PowerSeries K)}) (Ideal.subset_span (Set.mem_singleton _))
    (fun n => (series_step d n).2.2)
  exact ⟨c,fun n => by
    rw [← Ideal.mem_span_singleton,← Ideal.span_singleton_pow]
    exact h n⟩

theorem multiply_limit {n : ℕ} (s : Approximation r f n)
    {u v : A} {c : PowerSeries K} (x : r X^n ∣ s.u - u)
    (y : r X^n ∣ s.v - v) (z : X^n ∣ s.c - c) : r X^n ∣ u*v - r c := by
  have t := map_dvd r z
  rw [map_pow,map_sub] at t
  have h : r X^n ∣ s.u*s.v - r s.c := (pow_dvd_pow _ (Nat.le_succ n)).trans s.error
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq] at x y t h ⊢
  rw [map_mul] at h ⊢
  rw [← x,← y,← t,h]
end

section
/-! I, §7.1. The two branch parameters lift with product in the base DVR. -/
variable {r : PowerSeries K →+* A} {f : A →+* SpecialChart K}
variable [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]

/-- The two given branch parameters lift simultaneously, without changing their
special values. No assumption on the order of the smoothing parameter is made. -/
theorem smoothing (d : Cut r f) :
    ∃ u v : A, ∃ c : PowerSeries K,
      f u = axis K 0 ∧ f v = axis K 1 ∧ X ∣ c ∧ u*v = r c := by
  have m : r X ∈ maximalIdeal A := d.nonunit
  obtain ⟨u,hu⟩ := limit_powers (f:=fun n => (series d n).u)
    m (fun n => (series_step d n).1)
  obtain ⟨v,hv⟩ := limit_powers (f:=fun n => (series d n).v)
    m (fun n => (series_step d n).2.1)
  obtain ⟨c,hc⟩ := base_limit d
  have reduce (a b : A) (h : r X^1 ∣ a-b) : f b = f a := by
    rw [pow_one,← d.kernel,map_sub,sub_eq_zero] at h
    exact h.symm
  have y : f u = axis K 0 := (reduce _ _ (hu 1)).trans (series d 1).left
  have z : f v = axis K 1 := (reduce _ _ (hv 1)).trans (series d 1).right
  have q : u * v = r c := by
    apply sub_eq_zero.mp
    exact all_powers (I:=maximalIdeal A) fun n => Ideal.mem_of_dvd _
      (multiply_limit (series d n) (hu n) (hv n) (hc n)) (Ideal.pow_mem_pow m n)
  refine ⟨u,v,c,y,z,?_,q⟩
  have t : f (r c) = 0 := by rw [← q,map_mul,y,z,axes]
  obtain ⟨p,h⟩ := X_dvd_iff.mpr (show constantCoeff (c - C (constantCoeff c)) = 0 by simp)
  have w := congrArg (f.comp r) h
  simp only [map_sub,map_mul,RingHom.comp_apply,d.zero,t,zero_mul,sub_eq_zero] at w
  rw [X_dvd_iff]
  exact (d.scalar _).symm.trans (by rw [← w,map_zero,map_zero])
end

end
end EPI.FastChain.Plumbing
