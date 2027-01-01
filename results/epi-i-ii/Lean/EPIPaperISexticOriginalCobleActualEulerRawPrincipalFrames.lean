import EPIPaperISexticOriginalCobleActualGammaAFirstOldIdealPowerFrame
import EPIPaperISexticOriginalCobleDVRActualGammaAFirstPhysicalProductFrame
import EPIPaperISexticOriginalCobleWNativePhysicalCellFrameFromFirst
import EPIPaperISexticOriginalCobleDVRSecondGlobalNativePrincipalRange
import EPIPaperISexticOriginalCobleDVRSecondActualEulerProduct
import EPIActualNativePulledProductSameInsertionSmallFrameValue
/-! Principal frames from the chosen first frame and the principal chart. Agreement with the
source and target frames on W is a separate condition. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualHorizontalPullbackFrame EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev T₁ (A : D K) (r : actualReesIndex (I K A)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K A) r).val
private abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev M (t : ℕ) := ((originalCobleDVRFirstMarkedExceptionalIdeal K (v K))^t).sheaf
private abbrev N (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev u (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev p₀ : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev BS (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
def originalCobleActualSecondRawPhysicalSourceFrame (A : D K)
    (hu : IsRegular (u K A)) (r : actualReesIndex (I K A)) (t : ℕ) :
    O (T₁ K A r).toScheme ≅ (N K t).restrict (T₁ K A r).ι :=
  restrictedPulledProductFrame (p K) (M K t) (U K A).val (T₁ K A r)
    (original_Coble_second_principal_chart_over_actual_first_affine K (v K) (U K A) r)
    (originalCobleActualGammaAFirstIdealPowerPhysicalFrame K A hu t)

abbrev originalCobleActualWCanonicalGammaAFinitePhysicalData (d : ℕ)
    (x : F K) (hx : x ∈ (U K (A₀ K)).val) : OriginalCobleWNativePhysicalCellFrameData K (v K) (z K) d p₀ :=
  originalCobleWNativePhysicalCellFrameData_of_first_twist K (v K) (z K) d p₀ (U K (A₀ K)) (Q K).s
    (originalCobleDVRFirst_nonempty_affine_sections_domain K (v K) (U K (A₀ K)) x hx)
    (originalCobleActualGammaAFirstPhysicalProductFrame K (A₀ K) d (2*(d/6)))

def originalCobleActualSecondGammaAFiniteRawTargetFrame (d : ℕ)
    (x : F K) (hx : x ∈ (U K (A₀ K)).val) :
    O (T₁ K (A₀ K) (Q K).s).toScheme ≅ (BS K d).restrict (T₁ K (A₀ K) (Q K).s).ι :=
  let D := originalCobleActualWCanonicalGammaAFinitePhysicalData K d x hx
  frameIso (BS K d) (T₁ K (A₀ K) (Q K).s) D.included.value D.included.basis

end EPIPaperISexticProj.E0AlgebraicSpecialization
