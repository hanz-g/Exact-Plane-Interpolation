import EPIActualPolynomialProjectiveBaseChange
import EPIActualPositiveProjTwistingAdjoint
import EPISharedNativeOriginalSignedPlaneHigherZero

/-! Pullback of nonnegative twists under the scalar graded map. The degree-one coordinate cover
gives vanishing of H^(q+2) for the plane in both coordinate conventions. See
BiranIINativePolynomialProjectiveScalarSignedTwist for signed twists. -/
namespace BiranII.NativePolynomialProjectiveScalarTwist
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualPolynomialProjectiveBaseChange
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w

theorem nativePolynomialScalarCoordinateCover (σ : Type w) (R : Type (max u w)) [CommRing R] :
    (⨆ i : σ, Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule σ R)
    (fun i : σ => MvPolynomial.X i) (MvPolynomial.irrelevant_eq_span_X σ R).le

section Scalar
variable (σ : Type w) (R S : Type (max u w)) [CommRing R] [CommRing S] [Algebra R S]

local notation "GR" => (MvPolynomial.homogeneousSubmodule σ R)
local notation "GS" => (MvPolynomial.homogeneousSubmodule σ S)
local notation "f" => (nativePolynomialProjectiveScalarProjection σ R S)

/-- Positive twist: the canonical adjoint of the actual graded scalar
map on the same labelled polynomial projective space. -/
def nativePolynomialScalarPositiveTwistIso (n : ℕ) :
    (Scheme.Modules.pullback f).obj (Proj.twistingSheaf GR (n : ℤ)) ≅
      Proj.twistingSheaf GS (n : ℤ) := by
  let p := nativePolynomialProjectiveScalarGradedMap σ R S
  let hp := native_polynomial_projective_scalar_relevant σ R S
  let a : σ → MvPolynomial σ R := MvPolynomial.X
  have ha : ∀ i, a i ∈ GR 1 := fun i => MvPolynomial.X_mem_homogeneousSubmodule i
  have hIso : IsIso (Proj.actualPositiveTwistingArrow p hp n) :=
    Proj.actual_positive_twisting_arrow_isIso_of_degree_one_cover p hp n a ha
      (nativePolynomialScalarCoordinateCover σ R)
  exact @asIso _ _ _ _ (Proj.actualPositiveTwistingArrow p hp n) hIso

end Scalar

theorem actual_native_fin3_scalar_pullback_positive_higher_zero
    (k K : Type u) [Field k] [Field K] [Algebra k K] (n q : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback
      (nativePolynomialProjectiveScalarProjection (Fin 3) k K)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 3) k) (n : ℤ))) (q+2)) := by
  let e := nativePolynomialScalarPositiveTwistIso (Fin 3) k K n
  exact (Scheme.Modules.subsingleton_cohomology_congr e (q+2)).mpr
    (EPIShared.NativeOriginalSignedPlaneHigherZero.actual_original_signed_plane_higher_zero K (n : ℤ)
      (by omega) q)

theorem actual_native_option_plane_scalar_pullback_positive_higher_zero
    (k K : Type u) [Field k] [Field K] [Algebra k K] (n q : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback
      (nativePolynomialProjectiveScalarProjection (Option (Fin 2)) k K)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (n : ℤ))) (q+2)) := by
  let e := nativePolynomialScalarPositiveTwistIso (Option (Fin 2)) k K n
  exact (Scheme.Modules.subsingleton_cohomology_congr e (q+2)).mpr
    (EPIShared.NativeOriginalSignedPlaneHigherZero.actual_original_option_plane_positive_higher_zero K n q)

end
end BiranII.NativePolynomialProjectiveScalarTwist
