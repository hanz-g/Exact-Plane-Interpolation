import EPIPaperISexticOriginalCobleDVRSecondExtendingTargetOldProducts
import EPIProjSignedHomogeneousShiftPower
/-! The exact literal original old canonical plane frame on any
actual inverse image of the standard X_i chart. Independent of
any isomorphism or normalization chosen on the DVR family. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualOpenDualFrame
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Old := OriginalCobleGluedOldArm K
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev H₀ (i : Fin 3) := Proj.basicOpen (planeGrade K) (MvPolynomial.X i : MvPolynomial (Fin 3) K)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def originalCobleActualOldPhysicalPlaneFrame
    (V : (Old K).Opens) (i : Fin 3)
    (hV : V ≤ (p₀ K) ⁻¹ᵁ H₀ K i) (d : ℕ) :
    O V.toScheme ≅ (originalCobleOldActualPulledTwist K d).restrict V.ι :=
  let L := Proj.twistingSheaf (planeGrade K) (d : ℤ)
  let M := originalCobleOldActualPulledTwist K d
  let hi : (MvPolynomial.X i : MvPolynomial (Fin 3) K) ∈ planeGrade K 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ i)
  let e := signedNativeChartFrame (planeGrade K) hi (H₀ K i) le_rfl (d : ℤ)
  restrictNativeFrame M (homOfLE hV) (pullbackOpenFrame (p₀ K) (H₀ K i) L e)

theorem original_coble_old_physical_plane_canonical_frame_definition
    (V : (Old K).Opens) (i : Fin 3)
    (hV : V ≤ (p₀ K) ⁻¹ᵁ H₀ K i) (d : ℕ) :
    originalCobleActualOldPhysicalPlaneFrame K V i hV d =
      let L := Proj.twistingSheaf (planeGrade K) (d : ℤ)
      let M := originalCobleOldActualPulledTwist K d
      let hi : (MvPolynomial.X i : MvPolynomial (Fin 3) K) ∈ planeGrade K 1 :=
        (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ i)
      let e := signedNativeChartFrame (planeGrade K) hi (H₀ K i) le_rfl (d : ℤ)
      restrictNativeFrame M (homOfLE hV) (pullbackOpenFrame (p₀ K) (H₀ K i) L e) := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
