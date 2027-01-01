import EPI.TorsionDescent

/-! Choosing a direction at infinity disjoint from the leading form. The vanishing ideal of a binary point is generated degree by degree by the linear wedge. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
open Image EPIOneMarkedRees EPI.PolynomialJet MvPolynomial EPI.Leading
variable {K : Type*} [Field K] {f g r t : R K} {m n d : ℕ}
    {a b : Div} {v : Ten → K × K} {w : Fin 2 → K}

structure Direction (f : R K) (w : Fin 2 → K) : Prop where
  nonzero : ∃ i, w i ≠ 0
  outside : eval w (top f.totalDegree f) ≠ 0

theorem choose_direction [Infinite K] (l : f ≠ 0) (d : 0 < f.totalDegree) :
    ∃ w, Direction f w := by
  have z : top f.totalDegree f ≠ 0 :=
    fun t => ((EPI.Leading.vanish (f:=f) le_rfl).mp t).elim l (lt_irrefl _)
  obtain ⟨w,h⟩ := not_forall.mp (mt MvPolynomial.funext z)
  rw [map_zero] at h
  refine ⟨w,⟨?_,h⟩⟩
  by_contra! b
  have t : (0:K) • w = w := by rw [zero_smul];exact (funext b).symm
  have e := (homogeneousComponent_isHomogeneous f.totalDegree f).eval_smul 0 w
  rw [t,zero_pow d.ne',zero_mul] at e
  exact h e

theorem linear_nonzero (u : ∃ i, w i ≠ 0) : vanishAt w ≠ 0 := by
  intro e
  have a := congrArg (eval ![(1:K),0]) e
  have b := congrArg (eval ![(0:K),1]) e
  rw [vanishing,map_zero] at a b
  simp [wedge] at a b
  obtain ⟨i,t⟩ := u
  fin_cases i <;> contradiction

theorem linear_degree (w : Fin 2 → K) : (vanishAt w).totalDegree ≤ 1 := by
  by_cases h : vanishAt w = 0
  · simp [h]
  exact ((linear_vanish w).totalDegree h).le

theorem point_factor (u : ∃ i, w i ≠ 0) (l : r.IsHomogeneous (d+1)) (m : eval w r = 0) :
    ∃ t : R K, t.IsHomogeneous d ∧ vanishAt w * t = r := by
  let A := EPI.Leading.forms K d
  let B := EPI.Leading.forms K (d+1)
  let M : A →ₗ[K] B := ((LinearMap.mulLeft K (vanishAt w)).domRestrict _).codRestrict _
    fun g => by
      have a : g.val.IsHomogeneous d := g.property
      rw [mem_homogeneousSubmodule,add_comm d]
      exact (linear_vanish w).mul a
  let e : B →ₗ[K] K := (aeval w).toLinearMap.domRestrict _
  have h : Function.Injective M := fun _ _ a =>
    Subtype.ext (mul_left_cancel₀ (linear_nonzero u) (congrArg Subtype.val a))
  obtain ⟨i,p⟩ := u
  have s : Function.Surjective e := by
    intro a
    refine ⟨⟨_,isHomogeneous_C_mul_X_pow (a / (w i)^(d+1)) i (d+1)⟩,?_⟩
    change eval w (C (a / (w i)^(d+1))*X i^(d+1)) = a
    rw [map_mul,map_pow,eval_C,eval_X,div_mul_cancel₀ _ (pow_ne_zero _ p)]
  have j : LinearMap.range M = LinearMap.ker e := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x,rfl⟩
      rw [LinearMap.mem_ker]
      change eval w (vanishAt w*x.val) = 0
      rw [map_mul,vanish_self,zero_mul]
    have t := e.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr s,finrank_top,finrank_self] at t
    have hb : finrank K B = d+1+1 := EPI.Leading.forms_rank K _
    rw [hb] at t
    rw [LinearMap.finrank_range_of_inj h]
    change _ ≤ finrank K (EPI.Leading.forms K d)
    rw [EPI.Leading.forms_rank]
    omega
  obtain ⟨g,k⟩ := (show (⟨r,l⟩:B) ∈ LinearMap.range M by rw [j,LinearMap.mem_ker];exact m)
  exact ⟨_,g.property,congrArg Subtype.val k⟩

end
end EPI.Incidence.Coble.Torsion
