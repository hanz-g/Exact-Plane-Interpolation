import EPIActualSiteLinearHomNativeRestriction
import EPIPaperISexticOriginalCobleOldExceptionalLocalLinearDual

/-! The same genuine frame continues to be a frame on every smaller
actual open. This produces the cofinal opens required by the sheaf
comparison, not merely one neighbourhood at each original point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenDualFrame
universe u
variable {X : Scheme.{u}} (A : X.Modules) {U V : X.Opens}

/-- Restrict an actual frame using the same geometric comparisons as
restriction of the native local Hom sheaf. -/
def restrictNativeFrame (f : V ⟶ U)
    (frame : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ A.restrict U.ι) :
    SheafOfModules.unit V.toScheme.ringCatSheaf ≅ A.restrict V.ι :=
  let i := X.homOfLE (leOfHom f)
  (restrictUnitIso i).symm ≪≫ (restrictFunctor i).mapIso frame ≪≫
    nativeOpenRestrictComparison A f

end EPI.ActualOpenDualFrame

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.ActualOpenDualFrame
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- In each actual open containing a point, a smaller open is a real
frame neighbourhood for every power of the original exceptional ideal. -/
theorem originalCobleOld_exceptionalPower_cofinal_frames
    (U : (OriginalCobleGluedOldArm K).Opens) (x : OriginalCobleGluedOldArm K) (hx : x ∈ U) :
    ∃ V : (OriginalCobleGluedOldArm K).Opens, V ≤ U ∧ x ∈ V ∧ ∀ t : ℕ,
      Nonempty (SheafOfModules.unit V.toScheme.ringCatSheaf ≅
        ((originalCobleOldExceptionalIdeal K)^t).sheaf.restrict V.ι) := by
  obtain ⟨W, hW, _, hJ⟩ := originalCobleOld_ideal_modules_locally_trivial_together K x
  refine ⟨W ⊓ U, inf_le_right, ⟨hW,hx⟩, fun t => ?_⟩
  obtain ⟨e⟩ := hJ t
  exact ⟨restrictNativeFrame _ (homOfLE inf_le_left) e⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
