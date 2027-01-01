import EPIActualNativeLineHomCancellationGlobal
import EPIActualNativeHomLinearIsoConjugation
import EPIActualNativeUnitHomExplicitScalarTopLinear

/-! For a cofinally framed actual line L, the genuine section space
of a cofinally framed actual M is the same-field native Hom into
M tensor L. The existing native Hom cancellation provides the map. -/
noncomputable section
namespace EPI.ActualNativeHomScalar
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNativeLineHomCancellation
open EPI.ActualNativeExplicitScalarTop
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}}
private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

theorem actual_native_sections_same_line_tensor_Hom_linear_equiv
    (a : R →+* Γ(X,⊤)) (M L : X.Modules) (hM : HasNativeCofinalFrames M)
    (hL : HasNativeCofinalFrames L) :
    letI := actualNativeTopModule a M
    letI := actualNativeHomModule a L (siteTensor M L)
    Nonempty (Γ(M,⊤) ≃ₗ[R] (L ⟶ siteTensor M L)) := by
  let _ := actualNativeTopModule a M
  let _ := actualNativeHomModule a L (siteTensor M L)
  let _ := actualNativeHomModule a (O X) M
  let _ := actualNativeHomModule a (siteTensor (O X) L) (siteTensor M L)
  let H := nativeLinearHomModuleSheaf (O X) M
  let T := nativeLinearHomModuleSheaf (siteTensor (O X) L) (siteTensor M L)
  let _ := actualNativeTopModule a H
  let _ := actualNativeTopModule a T
  obtain ⟨c⟩ := actual_native_Hom_tensor_cancellation_of_cofinal_frames (O X) M L
    (native_unit_has_cofinal_frames (X := X)) hM hL
  let h₀ := actualNativeUnitHomTopLinearEquiv a M
  let h₁ := actualNativeGlobalHomSectionsLinearEquiv a (O X) M
  let h₂ := actualNativeTopIsoLinearEquiv a c.symm
  let h₃ := actualNativeGlobalHomSectionsLinearEquiv a (siteTensor (O X) L) (siteTensor M L)
  let e : siteTensor (O X) L ≅ L := TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf L
  let h₄ := actualNativeHomLinearIsoConjugation a e.symm (Iso.refl (siteTensor M L))
  exact ⟨h₀.symm.trans (h₁.trans (h₂.trans (h₃.symm.trans h₄)))⟩

end EPI.ActualNativeHomScalar
