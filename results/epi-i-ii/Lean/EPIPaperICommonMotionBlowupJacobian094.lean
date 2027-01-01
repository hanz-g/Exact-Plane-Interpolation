import EPIPaperICommonNormalDirectionsLogExact094
import EPIPaperICommonMotionDualExact094

/-! I 2.6. Both charts of the blowup Jacobian and their sheaf duals. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPI.Incidence.NormalDirections.Tangent
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open CategoryTheory.Limits
open scoped AlgebraicGeometry Classical
universe u
variable {X Y : Scheme.{u}}
open EPI.Incidence.NormalDirections
open TauCeti.AlgebraicGeometry

section
/-! Paper I, Proposition 2.6. Dual of the blowup Jacobian, in both orderings of the affine coordinates. -/
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (F : M →ₗ[R] N)
  (b : Module.Basis (Fin 2) R M) (c : Module.Basis (Fin 2) R N)
  (σ : Equiv.Perm (Fin 2)) (x t : R)
  (fx : F (b (σ 0)) = c 0)
  (fy : F (b (σ 1)) = t • c 0 + x • c 1)

include fx fy

theorem chart_dual_injective (reg : IsLeftRegular x) :
    Function.Injective (fun v : Module.Dual R N => v.comp F) := by
  intro u v h
  have h₀ := LinearMap.congr_fun h (b (σ 0))
  have h₁ := LinearMap.congr_fun h (b (σ 1))
  simp only [LinearMap.comp_apply,fx,fy,map_add,_root_.map_smul,smul_eq_mul] at h₀ h₁
  rw [h₀] at h₁
  have z : u (c 1) = v (c 1) := reg (add_left_cancel h₁)
  apply c.ext
  intro i
  fin_cases i
  · exact h₀
  exact z

theorem chart_dual_log (v : Module.Dual R M) :
    (∃ u : Module.Dual R N, x ∣ u (c 0) ∧ u.comp F = v) ↔
      (∀ k, x ∣ v (b k)) := by
  constructor
  · rintro ⟨u,h,rfl⟩ k
    obtain ⟨k,rfl⟩ := σ.surjective k
    fin_cases k
    · change x ∣ u (F (b (σ 0)))
      rw [fx]
      exact h
    · change x ∣ u (F (b (σ 1)))
      rw [fy,map_add,_root_.map_smul,_root_.map_smul,smul_eq_mul,smul_eq_mul]
      exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)
  · intro h
    obtain ⟨r,hr⟩ := dvd_sub (h (σ 1)) (dvd_mul_of_dvd_right (h (σ 0)) t)
    let u : Module.Dual R N := c.constr R (fun i => if i = 0 then v (b (σ 0)) else r)
    have z : u (c 0) = v (b (σ 0)) := by simp [u]
    have s : u (c 1) = r := by simp [u]
    refine ⟨u,z.symm ▸ h (σ 0),?_⟩
    apply b.ext
    intro k
    obtain ⟨k,rfl⟩ := σ.surjective k
    fin_cases k
    · change u (F (b (σ 0))) = v (b (σ 0))
      rw [fx,z]
    · change u (F (b (σ 1))) = v (b (σ 1))
      rw [fy,map_add,_root_.map_smul,_root_.map_smul,smul_eq_mul,smul_eq_mul,z,s,← hr,add_sub_cancel]
end

section
/-! Paper I, Proposition 2.6. Stalkwise lifting under the actual sheaf transpose. -/
variable {A B : X.Modules} [A.IsFinitePresentation] [B.IsFinitePresentation]
  (F : A ⟶ B) (x : X)

theorem transpose_dual (v : (functional B).presheaf.stalk x) :
    dualAt A x ((transposeMap F).stalkₗ x v) =
      (dualAt B x v).comp (F.stalkₗ x) :=
  LinearMap.ext fun z => transpose_stalk F x v z

theorem transpose_bijective (h : Function.Bijective (F.stalkₗ x)) :
    Function.Bijective ((transposeMap F).stalkₗ x) := by
  constructor
  · intro v w e
    have t := congrArg (dualAt A x) e
    rw [transpose_dual,transpose_dual] at t
    apply (dualAt B x).injective
    ext z
    obtain ⟨a,rfl⟩ := h.2 z
    exact LinearMap.congr_fun t a
  · intro v
    let e := LinearEquiv.ofBijective (F.stalkₗ x) h
    obtain ⟨w,hw⟩ := (dualAt B x).surjective ((dualAt A x v).comp e.symm.toLinearMap)
    refine ⟨w,(dualAt A x).injective ?_⟩
    rw [transpose_dual,hw]
    ext z
    exact congrArg (dualAt A x v) (e.symm_apply_apply z)

variable (b : Module.Basis (Fin 2) (X.presheaf.stalk x) (A.presheaf.stalk x))
  (c : Module.Basis (Fin 2) (X.presheaf.stalk x) (B.presheaf.stalk x))
  (σ : Equiv.Perm (Fin 2)) (s t : X.presheaf.stalk x)
  (fx : F.stalkₗ x (b (σ 0)) = c 0)
  (fy : F.stalkₗ x (b (σ 1)) = t • c 0 + s • c 1)
include fx fy

theorem transpose_chart_injective (reg : IsLeftRegular s) :
    Function.Injective ((transposeMap F).stalkₗ x) := by
  intro v w e
  have q := congrArg (dualAt A x) e
  rw [transpose_dual,transpose_dual] at q
  exact (dualAt B x).injective
    (chart_dual_injective (F.stalkₗ x) b c σ s t fx fy reg q)

theorem transpose_chart_log (v : (functional A).presheaf.stalk x) :
    (∃ u : (functional B).presheaf.stalk x, s ∣ dualAt B x u (c 0) ∧
      (transposeMap F).stalkₗ x u = v) ↔
      ∀ k, s ∣ dualAt A x v (b k) := by
  rw [← chart_dual_log (F.stalkₗ x) b c σ s t fx fy]
  constructor
  · rintro ⟨u,h,rfl⟩
    exact ⟨dualAt B x u,h,(transpose_dual F x u).symm⟩
  · rintro ⟨θ,h,e⟩
    obtain ⟨u,rfl⟩ := (dualAt B x).surjective θ
    exact ⟨u,h,(dualAt A x).injective ((transpose_dual F x u).trans e)⟩
end

end
end EPI.Incidence.PlaneMotion
