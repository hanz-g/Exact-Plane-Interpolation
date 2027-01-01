import EPIEllipticBinaryParameterComparison
import Mathlib.RingTheory.PowerSeries.Substitution

/-! A formal parameter with nonzero tangent yields an algebra automorphism even in positive characteristic. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
open LinearMap Module
open scoped TensorProduct
variable {n d : ℕ} (e : PowerSeries K ≃ₐ[K] PowerSeries K)
variable {p : PowerSeries K}


theorem disc_exists (a : constantCoeff p = 0) (b : coeff 1 p ≠ 0) :
    ∃ e : PowerSeries K ≃ₐ[K] PowerSeries K, e X = p := by
  let u := isUnit_iff_ne_zero.mpr b
  let t := p.substInvOfIsUnit u
  have h : HasSubst p := HasSubst.of_constantCoeff_zero a
  have w : HasSubst t := HasSubst.substInvOfIsUnit p u
  let f : PowerSeries K →ₐ[K] PowerSeries K := substAlgHom h
  let g : PowerSeries K →ₐ[K] PowerSeries K := substAlgHom w
  have l (x : PowerSeries K) : g (f x) = x := by
    unfold f g
    rw [coe_substAlgHom,coe_substAlgHom,subst_comp_subst_apply h w,
      subst_substInvOfIsUnit_right p a u,X_subst]
  have r (x : PowerSeries K) : f (g x) = x := by
    unfold f g
    rw [coe_substAlgHom,coe_substAlgHom,subst_comp_subst_apply w h,
      subst_substInvOfIsUnit_left p a u,X_subst]
  exact ⟨AlgEquiv.ofBijective f ⟨Function.LeftInverse.injective (g:=g) l,
     Function.RightInverse.surjective (g:=g) r⟩,substAlgHom_X h⟩

theorem parameter_tangent : constantCoeff (e X) = 0 ∧ coeff 1 (e X) ≠ 0 := by
  have h := X_dvd_iff.mp (image_variable e)
  refine ⟨h,fun f => ?_⟩
  have u : X^2 ∣ e X := by
    rw [X_pow_dvd_iff]
    intro i hi
    interval_cases i
    · rwa [coeff_zero_eq_constantCoeff_apply]
    · exact f
  have z := X_pow_dvd_iff.mp ((order_iff e _).mp u) 1 (by decide)
  simp at z

end
end EPI.Elliptic.Binary
