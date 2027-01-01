import EPIDirectionConormal

/-! Paper I, Section 2. Compute the parameter arrow in the ideal before restricting to the curve. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.LineExtension
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ExtRow
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open scoped AlgebraicGeometry
universe u
variable {X Z : Scheme.{u}}

section
/-! Tensoring with the actual function in the ideal gives the native multiplication map. -/
variable (I : X.IdealSheafData) (M : X.Modules)

def fromSite : siteTensor M I.sheaf ≅ M ⊗ I.sheaf :=
  TauCeti.SheafOfModules.tensorProductIso X.sheaf M I.sheaf ≪≫
    (SheafOfModules.tensorUnderlyingIso M I.sheaf).symm

theorem site_pure {U : X.Opens} (s : Γ(I.sheaf,U)) (m : Γ(M,U)) :
    (fromSite I M).inv.app U (tmulRight M s m) = pureSection M I.sheaf U m s := by
  exact tensorUnderlyingIso_hom_app_tmulRight M s m

theorem multiply_section (s : Γ(I.sheaf,⊤)) :
    M.tensorWithSection s ≫ (fromSite I M).inv ≫ nativeIdealLineMultiplication I M =
      globalSectionsSmul M (I.sheafι.app ⊤ s) := by
  ext U m
  rw [Hom.comp_app,ConcreteCategory.comp_apply,Hom.comp_app,ConcreteCategory.comp_apply,
    tensorWithSection_app_apply,site_pure,actual_native_ideal_line_mul_pure]
  rfl
end

section
/-! Read the pullback extension on the ideal before restricting to the curve. -/
variable {A U : X.Modules} (I : X.IdealSheafData)
  (D : ExtRow A A) (b : U ⟶ A)

/-- Lifting the parameter through the ideal determines the first arrow
before any restriction or choice of local frame. -/
theorem parameter_lift (s : Γ(I.sheaf,⊤))
    (h : globalSectionsSmul D.E (I.sheafι.app ⊤ s) = D.p ≫ D.i)
    (hE : HasNativeCofinalFrames D.E)
    (e : (D.along b).E ≅ siteTensor D.E I.sheaf)
    (he : e.hom ≫ nativeIdealLineMultiplication I D.E = Limits.pullback.fst D.p b) :
    D.p ≫ (D.along b).i ≫ e.hom ≫ (fromSite I D.E).hom = D.E.tensorWithSection s := by
  obtain ⟨_,k⟩ := actual_native_closed_ideal_line_shortExact I D.E hE
  have : Mono (nativeIdealLineMultiplication I D.E) := k.mono_f
  apply (cancel_mono (fromSite I D.E).inv).mp
  apply (cancel_mono (nativeIdealLineMultiplication I D.E)).mp
  simp only [Category.assoc,Iso.hom_inv_id_assoc,he]
  change D.p ≫ D.into b ≫ Limits.pullback.fst D.p b =
    D.E.tensorWithSection s ≫ (fromSite I D.E).inv ≫ nativeIdealLineMultiplication I D.E
  rw [ExtRow.into_fst,multiply_section,h]
end

end
end EPI.Incidence.Coble.NormalPencil
