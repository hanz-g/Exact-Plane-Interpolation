import EPI.SeamMixedOverlap
import TauCeti.AlgebraicGeometry.Gluing.Pushout

/-! Inversion is an involution of the punctured affine line. -/
namespace EPI.Incidence.Coble.LineScheme
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
abbrev Common (K : Type u) [Field K] := Localization.Away (X : Polynomial K)

def inc (K : Type u) [Field K] : Polynomial K →ₐ[K] Common K :=
  IsScalarTower.toAlgHom K _ _

def invT (K : Type u) [Field K] : Common K :=
  IsLocalization.Away.invSelf (X : Polynomial K)

theorem inverse (K : Type u) [Field K] : inc K X * invT K = 1 :=
  IsLocalization.Away.mul_invSelf (X : Polynomial K)

def opposite (K : Type u) [Field K] : Polynomial K →ₐ[K] Common K := aeval (invT K)

theorem opposite_X (K : Type u) [Field K] : opposite K X = invT K := aeval_X _

theorem opposite_unit (K : Type u) [Field K] : IsUnit (opposite K X) := by
  rw [opposite_X]
  exact isUnit_of_mul_isUnit_right (show IsUnit (inc K X * invT K) by rw [inverse]; exact isUnit_one)

def swap (K : Type u) [Field K] : Common K →ₐ[K] Common K :=
  IsLocalization.Away.liftAlgHom X (opposite_unit K)

theorem swap_inc (K : Type u) [Field K] : (swap K).comp (inc K) = opposite K :=
  AlgHom.ext (fun x => IsLocalization.Away.lift_eq (S:=Common K) X
    (g:=(opposite K).toRingHom) (opposite_unit K) x)

theorem swap_invT (K : Type u) [Field K] : swap K (invT K) = inc K X := by
  have h := congrArg (swap K) (inverse K)
  rw [map_mul,map_one,← AlgHom.comp_apply,swap_inc] at h
  apply (opposite_unit K).mul_left_cancel
  rw [h,opposite_X,mul_comm,inverse]

theorem swap_twice (K : Type u) [Field K] :
    (swap K).comp (swap K) = AlgHom.id K (Common K) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (X : Polynomial K))
  apply Polynomial.algHom_ext
  change swap K ((swap K).comp (inc K) X) = inc K X
  rw [swap_inc,opposite_X,swap_invT]

end
end EPI.Incidence.Coble.LineScheme
