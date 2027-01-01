import EPIPaperISexticOriginalCobleDVRActualEulerBranchNativePoint
import EPIPaperISexticOriginalCobleDVRActualEulerBranchNativeBaseArrow
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteCentralPair
import EPIPaperISexticOriginalCobleDVRSecondActualGammaSeamZeroRatio

/-! The very localized polynomial contact point lands on the original
closed Γ seam in the actual global W. Its base point is the original
ordered marked branch. No global Euler product is needed for this fact. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev J (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev s := originalCobleDVRSecondCentralGammaToW K (v K)

theorem originalCobleDVRActualGammaAFiniteEulerOrdered_seam
    (A : D K) (Q : Q₀ K A) :
    j K A≫s K =
      Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff.comp Q.R.e₁.toRingHom))≫
        originalCobleDVRSecondGlobalWNativeChart K (v K) (U K A) Q.s :=
  originalCobleDVRSecondGammaSeam_is_zero_tau_over_g K (v K) (originalCobleDVRActualGammaAFiniteCentralPair K A Q)
    Q.R.e₁ Q.R.e₁C Q.R.e₁X

private abbrev M {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) := Spec.map (CommRingCat.ofHom f)

theorem originalCobleDVRActualEulerBranch_native_point_on_original_seam
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=originalCobleGammaConormalAChart K) :
    Spec.map (CommRingCat.ofHom (originalCobleActualEulerBranchPointRead K i))≫
      originalCobleDVRActualEulerBranchNativeArrow K A Q e i =
      Spec.map (CommRingCat.ofHom (originalOrderedABranchRead K i).toRingHom)≫
        originalCobleGammaConormalAChart K≫s K := by
  let E := originalCobleActualEulerBranchPointRead K i
  let Φ := originalCobleDVRActualEulerBranchNativeRingMap K A Q e i
  let α := Polynomial.constantCoeff.comp Q.R.e₁.toRingHom
  let β := (originalOrderedABranchRead K i).toRingHom
  let n := originalCobleDVRSecondGlobalWNativeChart K (v K) (U K A) Q.s
  let η := e.toRingHom
  have hE : E.comp Φ=(β.comp η).comp α :=
    originalCobleDVRActualEulerBranchNativePointRead_factor K A Q e i
  change M E≫M Φ≫n=M β≫originalCobleGammaConormalAChart K≫s K
  calc
    _ = M (E.comp Φ)≫n := (Category.assoc _ _ _).symm.trans
      (congrArg (·≫n) (EPIPaperISexticProj.E0AlgebraicSpecialization.seam_spec_comp Φ E))
    _ = M ((β.comp η).comp α)≫n := congrArg (fun f => M f≫n) hE
    _ = M (β.comp η)≫M α≫n := (congrArg (·≫n) (EPIPaperISexticProj.E0AlgebraicSpecialization.seam_spec_comp α (β.comp η)).symm).trans
      (Category.assoc _ _ _)
    _ = M (β.comp η)≫j K A≫s K :=
      congrArg (M (β.comp η)≫·) (originalCobleDVRActualGammaAFiniteEulerOrdered_seam K A Q).symm
    _ = M β≫M η≫j K A≫s K :=
      (congrArg (·≫j K A≫s K) (EPIPaperISexticProj.E0AlgebraicSpecialization.seam_spec_comp η β).symm).trans (Category.assoc _ _ _)
    _ = M β≫(M η≫j K A)≫s K := congrArg (M β≫·) (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun f => M β≫f≫s K) he

end EPIPaperISexticProj.E0AlgebraicSpecialization
