import EPIActualNativeLineHomCancellationGlobal
import EPIActualNativeUnitLinearHomSheafIso
import EPIActualNativeLinearHomSheafConjugation
/-! Same actual native framed line tensor factor cancels in the
actual native Hom sheaf, identifying Hom(L,M⊗L) with M itself. -/
noncomputable section
namespace EPI.ActualNativeSameLineTensorHomSheaf
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection EPI.ActualNativeLineHomCancellation
open EPI.ActualNativeUnitLinearHomSheafIso EPI.ActualNativeLinearHomSheafConjugation
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_same_line_tensor_Hom_sheaf_iso
    {X : Scheme.{u}} (M L : X.Modules) (hM : HasNativeCofinalFrames M)
    (hL : HasNativeCofinalFrames L) :
    Nonempty (nativeLinearHomModuleSheaf L (siteTensor M L) ≅ M) := by
  obtain ⟨c⟩ := actual_native_Hom_tensor_cancellation_of_cofinal_frames (O X) M L
    (native_unit_has_cofinal_frames (X := X)) hM hL
  let e : siteTensor (O X) L ≅ L :=
    TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf L
  let e₀ := actualNativeLinearHomSheafConjugationIso e (Iso.refl (siteTensor M L))
  exact ⟨e₀ ≪≫ c ≪≫ (actualNativeUnitLinearHomSheafIso M).symm⟩
end EPI.ActualNativeSameLineTensorHomSheaf
