import EPIPaperISexticOriginalCobleDVRGenericPlaneCartesian
import EPIActualPositiveProjTwistingAdjoint
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! The literal original nonnegative plane twisting module base
changes along the exact same marked generic coefficient plane.
Its comparison is the official graded-map twisting adjoint. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev H := MvPolynomial.homogeneousSubmodule (Fin 3) (FractionRing (PowerSeries K))
private abbrev p := originalCobleDVRGenericPlaneGradedMap K
private abbrev hp := originalCobleDVRGenericPlaneGradedMap_relevant K
private abbrev f := originalCobleDVRGenericPlaneToDVR K

theorem original_coble_actual_generic_plane_positive_twist_isIso (d : ℕ) :
    IsIso (Proj.actualPositiveTwistingArrow (p K) (hp K) d) := by
  let Y : Fin 3 → MvPolynomial (Fin 3) (PowerSeries K) := MvPolynomial.X
  have hY (i : Fin 3) : Y i ∈ G K 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ i)
  have hC : (⨆ i, Proj.basicOpen (G K) (Y i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (G K) Y (MvPolynomial.irrelevant_eq_span_X (Fin 3) (PowerSeries K)).le
  exact Proj.actual_positive_twisting_arrow_isIso_of_degree_one_cover (p K) (hp K) d Y hY hC

def originalCobleDVRGenericPlanePositiveTwistIso (d : ℕ) :
    (pullback (f K)).obj (Proj.twistingSheaf (G K) (d : ℤ)) ≅
      Proj.twistingSheaf (H K) (d : ℤ) :=
  let _ := original_coble_actual_generic_plane_positive_twist_isIso K d
  asIso (Proj.actualPositiveTwistingArrow (p K) (hp K) d)

theorem original_coble_actual_generic_plane_twist_iso_hom (d : ℕ) :
    (originalCobleDVRGenericPlanePositiveTwistIso K d).hom =
      Proj.actualPositiveTwistingArrow (p K) (hp K) d := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
