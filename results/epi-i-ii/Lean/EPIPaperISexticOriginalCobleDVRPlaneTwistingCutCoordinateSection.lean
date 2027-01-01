import EPIPaperISexticOriginalCobleDVRPlaneTwistingCutPositiveIso
import EPIActualNativePullbackSections

/-! The actual coefficient-cut O(n) iso pulls the literal
homogeneous coordinate power to the SAME original old coordinate
power. This is the native adjunction value, not only the O(n) iso. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev H := EPIPaperI.ActualPlaneChartZero.grade K
private abbrev f := originalCobleDVRPlaneCut K
private abbrev M (n : ℕ) := Proj.twistingSheaf (G K) (n : ℤ)
private abbrev N (n : ℕ) := Proj.twistingSheaf (H K) (n : ℤ)

def originalCobleDVRPlanePositiveCoordinatePower (n : ℕ) (i : Fin 3) : G K n :=
  ⟨(MvPolynomial.X i)^n, by
    have h : (MvPolynomial.X i : MvPolynomial (Fin 3) (PowerSeries K)) ∈ G K 1 :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ i)
    simpa using SetLike.pow_mem_graded n h⟩

def originalCobleOldPlanePositiveCoordinatePower (n : ℕ) (i : Fin 3) : H K n :=
  ⟨(MvPolynomial.X i)^n, by
    have h : (MvPolynomial.X i : MvPolynomial (Fin 3) K) ∈ H K 1 :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ i)
    simpa using SetLike.pow_mem_graded n h⟩

abbrev originalCobleDVRPlanePositiveCoordinateSection (n : ℕ) (i : Fin 3) : Γ(M K n,⊤) :=
  Proj.toTwistingSheaf (G K) (rfl : (n:ℤ)=(n:ℤ)) ⊤
    (originalCobleDVRPlanePositiveCoordinatePower K n i)

abbrev originalCobleOldPlanePositiveCoordinateSection (n : ℕ) (i : Fin 3) : Γ(N K n,⊤) :=
  Proj.toTwistingSheaf (H K) (rfl : (n:ℤ)=(n:ℤ)) ⊤
    (originalCobleOldPlanePositiveCoordinatePower K n i)

theorem original_coble_actual_positive_plane_cut_coordinate_section (n : ℕ) (i : Fin 3) :
    (originalCobleDVRPlaneTwistingCut_positive_iso K n).hom.app ⊤
      (actualNativePullSection (f K) (M K n) ⊤ (originalCobleDVRPlanePositiveCoordinateSection K n i)) =
        originalCobleOldPlanePositiveCoordinateSection K n i := by
  let s := originalCobleDVRPlanePositiveCoordinatePower K n i
  let T := originalCobleDVRPlaneTwistingCut K (n:ℤ)
  have hs : (⟨(originalCobleDVRPlaneGradedCut K) s,
      Graded.map_mem (originalCobleDVRPlaneGradedCut K) s.property⟩ : H K n) =
        originalCobleOldPlanePositiveCoordinatePower K n i := by
    apply Subtype.ext
    change (originalCobleDVRPlaneGradedCut K) ((MvPolynomial.X i)^n) = (MvPolynomial.X i : MvPolynomial (Fin 3) K)^n
    rw [map_pow]
    exact congrArg (·^n) (MvPolynomial.map_X (PowerSeries.constantCoeff (R := K)) i)
  have hUnit : T.app ⊤ (actualNativePullSection (f K) (M K n) ⊤
      (originalCobleDVRPlanePositiveCoordinateSection K n i)) =
      (originalCobleDVRPlaneTwistingCutPush K (n:ℤ)).app ⊤
        (originalCobleDVRPlanePositiveCoordinateSection K n i) :=
    congrArg (fun m : M K n ⟶ (pushforward (f K)).obj (N K n) =>
      m.app ⊤ (originalCobleDVRPlanePositiveCoordinateSection K n i))
      (originalCobleDVRPlaneTwistingCut_unit_comp K (n:ℤ))
  exact hUnit.trans
    ((originalCobleDVRPlaneTwistingCutPush_homogeneous_section K n ⊤ s).trans
      (congrArg (Proj.toTwistingSheaf (H K) (rfl : (n:ℤ)=(n:ℤ)) (f K ⁻¹ᵁ ⊤)) hs))

end EPIPaperISexticProj.E0AlgebraicSpecialization
