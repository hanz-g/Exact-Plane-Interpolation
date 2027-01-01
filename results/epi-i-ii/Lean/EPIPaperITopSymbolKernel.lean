import EPIPaperISplitPredecessors

/-! Division by t identifies the zero-top part of either
profile with the previous layer. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t g : A} {p q w u m r : ℕ} {ρ : A →+* B}
variable {a b h j k : ℕ}

variable [IsDomain A] [IsDomain B] [DecompositionMonoid B] (C : Crossing A B)

omit [IsDomain A] [IsDomain B] [DecompositionMonoid B] in
theorem raise (x t : A) (q w : ℕ) (e : g ∈ initialWeightIdeal x t q w) :
    t*g ∈ initialWeightIdeal x t q (w+1) := by
  unfold initialWeightIdeal at e
  induction e using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,k,e,rfl⟩ := hz
    rw [mul_comm, mul_assoc,← pow_succ]
    exact monomial_mem_initialWeightIdeal _ _ _ _ _ _ (by omega)
  | zero => rw [mul_zero]; exact Ideal.zero_mem _
  | add z z' _ _ u v => rw [mul_add];exact Ideal.add_mem _ u v
  | smul c z _ u => rw [smul_eq_mul,mul_left_comm];exact Ideal.mul_mem_left _ c u

theorem Crossing.off_top (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (f : g ∈ C.profile q p a b (q*a)) (d : (C.ρ C.x)^(a+1) ∣ C.ρ g) :
    ∃ z, z ∈ C.profile q p a b (q*a-1) ∧ g-C.t*z ∈ C.weight q (q*a+1) := by
  rw [C.profile_eq hq hp le_rfl,Nat.sub_self,Nat.sub_zero] at f
  obtain ⟨u,hu,v,⟨fx,fy⟩,rfl⟩ := Submodule.mem_sup.mp f
  obtain ⟨_,_,r,z,rfl,hz,_⟩ := C.top hq hp ha hb fx fy
  have h := C.par.special_dvd hq hu
  rw [ceil_successor hq] at h
  rw [map_add,map_add,map_mul C.ρ C.t,C.par.vanish,zero_mul,add_zero,
    map_mul,map_mul,map_pow,map_pow,dvd_add_right h,pow_succ,mul_assoc,
    mul_dvd_mul_iff_left (pow_ne_zero _ C.hx)] at d
  have dr : r ∈ baseCurve C.x C.t := C.par.coeff_mem.mpr (C.cop.pow_right.dvd_of_dvd_mul_left d)
  have hr := initial_monomial_coefficient_mod_curve (x:=C.x) (t:=C.t)
    (a:=r) (b:=0) q a 0 hq (by simpa using dr)
  rw [pow_zero,mul_one,zero_mul,sub_zero,Nat.add_zero] at hr
  refine ⟨z,hz,?_⟩
  rw [← add_assoc,add_sub_cancel_right,mul_right_comm (C.x^a),mul_comm (C.x^a)]
  exact Ideal.add_mem _ hu (Ideal.mul_mem_right _ _ hr)

end
end EPI.Incidence.Coble.TwoWeights
