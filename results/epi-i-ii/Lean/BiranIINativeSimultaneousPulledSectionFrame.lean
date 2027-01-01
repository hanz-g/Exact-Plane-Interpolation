import BiranIINativeOpenPulledSectionBasis
import BiranIINativeGloballyFramedBasisPullback

/-! A single ambient frame section pulls back to a frame on each actual
inverse-image open. The square is the original morphismRestrict square
and the two equal native section maps are compared by pullbackComp. -/
namespace BiranII.NativePulledSectionBasis
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualNativePullbackSections
open EPIPaperI.CriticalNativeUnitPullbackStructural BiranII.NativeOpenUnitSectionBijection
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_open_frame_has_simultaneous_pulled_basis
    {X : Scheme.{u}} (U : X.Opens) (M : X.Modules)
    (e : nativeUnit U.toScheme ≅ M.restrict U.ι) :
    ∃ s : Γ(M,U), ∀ {Y : Scheme.{u}} (f : Y ⟶ X), NativePulledSectionBasis f M U s := by
  let i : U.toScheme ⟶ X := U.ι
  let W := i ⁻¹ᵁ U
  let A := (pullback i).obj M
  let E : A ≅ nativeUnit U.toScheme := ((restrictFunctorIsoPullback i).app M).symm ≪≫ e.symm
  let r : Γ(M,U) → Γ(A,W) := actualNativePullSection i M U
  have hR : Function.Bijective r := actual_native_open_unit_section_bijective U U le_rfl M
  have hE : Function.Bijective (E.hom.app W) := ConcreteCategory.bijective_of_isIso _
  obtain ⟨s,hs⟩ := (hE.comp hR).2 (1 : Γ(U.toScheme,W))
  refine ⟨s,?_⟩
  intro Y f
  let V := f ⁻¹ᵁ U
  let j : V.toScheme ⟶ Y := V.ι
  let g : V.toScheme ⟶ U.toScheme := morphismRestrict f U
  have hG : NativePulledSectionBasis g A W (r s) :=
    actual_native_globally_framed_basis_pullback g A E W (r s) hs
  have hgi : NativePulledSectionBasis (g ≫ i) M U s :=
    (actual_native_pulled_basis_comp_iff i g M U s).mp hG
  have hEq : g ≫ i = j ≫ f := morphismRestrict_ι f U
  have hjf : NativePulledSectionBasis (j ≫ f) M U s :=
    (congrArg (fun a : V.toScheme ⟶ X => NativePulledSectionBasis a M U s) hEq).mp hgi
  have hJ : NativePulledSectionBasis j ((pullback f).obj M) V (actualNativePullSection f M U s) :=
    (actual_native_pulled_basis_comp_iff f j M U s).mpr hjf
  exact (actual_native_open_pulled_basis_iff V V le_rfl
    ((pullback f).obj M) (actualNativePullSection f M U s)).mp hJ

end
end BiranII.NativePulledSectionBasis
