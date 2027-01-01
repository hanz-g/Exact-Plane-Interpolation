import EPIPaperISexticOriginalCobleDVRActualEulerBranchAmbientOpenArrow
import EPIPaperISexticOriginalCobleDVRActualEulerBranchSeamPoint
import EPIPaperISexticOriginalCobleGammaAOrderedContact

/-! The residue point of the same branch localization, mapped through
the same corrected ambient g open, is literally the original contact
with the old labelled exceptional curve E_i in the second total family. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev T (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K A Q)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev x := originalCobleDVRSecondCentralOldInclusion K (v K)
private abbrev w := originalCobleDVRSecondGlobalWToCentral K (v K)
private abbrev c := originalCobleDVRSecondCentralToGlobal K (v K)
private abbrev s := originalCobleDVRSecondCentralGammaToW K (v K)
private abbrev γ := originalCobleActualStrictTransformInclusion K
private abbrev E (i : ActualE0BranchIndex) := pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K i.2)

theorem originalCobleDVRActualEulerBranchAmbientPoint_over_old_contact
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=originalCobleGammaConormalAChart K) :
    Spec.map (CommRingCat.ofHom (originalCobleActualEulerBranchPointRead K i))≫
      originalCobleDVRActualEulerBranchAmbientOpenArrow K A Q e i≫(T K A Q).val.ι =
      originalCobleGammaAOrderedContactToExceptional K i≫E K i≫x K≫c K := by
  let L := Spec.map (CommRingCat.ofHom (originalCobleActualEulerBranchPointRead K i))
  let F := originalCobleDVRActualEulerBranchNativeArrow K A Q e i
  let F₀ := originalCobleDVRActualEulerBranchAmbientOpenArrow K A Q e i
  let p := originalCobleGammaAOrderedContact K i
  have hPoint : L≫F=p≫s K :=
    (originalCobleDVRActualEulerBranch_native_point_on_original_seam K A Q e i he).trans
      ((Category.assoc _ _ _).symm)
  have hSeam : s K≫w K=γ K≫x K :=
    (originalCobleDVRSecondCentralGammaSeam_cartesian K (v K)).w.symm
  have hE : originalCobleGammaAOrderedContactToExceptional K i≫E K i=p≫γ K :=
    originalCobleGammaAOrderedContactToExceptional_over_old K i
  calc
    _ = L≫F≫(w K≫c K) :=
      congrArg (L≫·) (originalCobleDVRActualEulerBranchAmbientOpenArrow_over_W K A Q e i)
    _ = (L≫F)≫w K≫c K := (Category.assoc _ _ _).symm
    _ = (p≫s K)≫w K≫c K := congrArg (·≫w K≫c K) hPoint
    _ = p≫(s K≫w K)≫c K := by simp only [Category.assoc]
    _ = p≫(γ K≫x K)≫c K := congrArg (fun z => p≫z≫c K) hSeam
    _ = (p≫γ K)≫x K≫c K := by simp only [Category.assoc]
    _ = (originalCobleGammaAOrderedContactToExceptional K i≫E K i)≫x K≫c K :=
      congrArg (·≫x K≫c K) hE.symm
    _ = _ := Category.assoc _ _ _

end EPIPaperISexticProj.E0AlgebraicSpecialization
