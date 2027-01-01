import EPIActualNativeRegularIdealProductSameInsertion
import EPIActualNativeRegularProductPullbackAtlases
import EPISchemeActualIdealTimesModuleTensorSheafificationIso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic

/-! Normal-line comparison for the actual two principal-product ideal
modules, without assuming monoidal base change for every sheaf.
The retained divisor I has regular image on X, while J itself may
pull back to the zero image ideal. We keep its actual pulled module. -/
noncomputable section
namespace EPI.ActualNativeRegularProductNormalLine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeRegularIdealPullback
open EPI.ActualNativeRegularIdealProductSameInsertion EPI.ActualNativeRegularProductPullback
open EPI.ActualNativeFrameTransport EPI.ActualOpenModuleFrame EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem exists_actual_native_regular_product_normal_line
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I J : Y.IdealSheafData) (D : X.IdealSheafData)
    (hD : I.comap f = D) (hI : RegularPrincipalAroundEveryPoint I)
    (hJ : RegularPrincipalAroundEveryPoint J) (hR : RegularPrincipalAroundEveryPoint D)
    (eT : O Y ≅ (I*J).sheaf) :
    Nonempty (product D ((pullback f).obj J.sheaf) ≅ O X) := by
  obtain ⟨eP,_⟩ := exists_actual_native_regular_ideal_times_ideal_same_insertion I J hI hJ
  let M := J.sheaf
  let N := (pullback f).obj M
  have hM : HasNativeCofinalFrames M := ideal_hasNativeCofinalFrames J hJ
  obtain ⟨eR,_⟩ := exists_native_pullback_regular_product_iso_of_atlases
    f I D hD hI hR M N hM (Iso.refl _)
  exact ⟨eR.symm ≪≫ (pullback f).mapIso (eP ≪≫ eT.symm) ≪≫
    EPI.ActualPullbackOpenFrame.pullbackUnitIso f⟩

theorem exists_actual_native_regular_product_normal_named_tensor
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I J : Y.IdealSheafData) (D : X.IdealSheafData)
    (hD : I.comap f = D) (hI : RegularPrincipalAroundEveryPoint I)
    (hJ : RegularPrincipalAroundEveryPoint J) (hR : RegularPrincipalAroundEveryPoint D)
    (eT : O Y ≅ (I*J).sheaf) :
    Nonempty (TauCeti.SheafOfModules.tensorProduct X.sheaf D.sheaf
      ((pullback f).obj J.sheaf) ≅ O X) := by
  obtain ⟨e⟩ := exists_actual_native_regular_product_normal_line f I J D hD hI hJ hR eT
  let N := (pullback f).obj J.sheaf
  have hN : HasNativeCofinalFrames N :=
    pullback_hasNativeCofinalFrames f J.sheaf (ideal_hasNativeCofinalFrames J hJ)
  have hBasis : ∀ (U : X.Opens) (x : X), x ∈ U →
      ∃ (V : X.Opens), V ≤ U ∧ x ∈ V ∧
        ∃ s : Γ(N,V), Function.Bijective (fun r : Γ(X,V) => r • s) := by
    intro U x hx
    obtain ⟨V,hVU,hxV,⟨k⟩⟩ := hN U x hx
    let b := ambientCompatibleFrameSection N V k
    let j : V ⟶ V := homOfLE le_rfl
    have hj : j = 𝟙 V := Subsingleton.elim _ _
    have hb : N.presheaf.map j.op b = b := by
      rw [hj,op_id]
      exact ConcreteCategory.congr_hom (N.presheaf.map_id (op V)) b
    have hB := ambientCompatibleFrameSection_bijective N V k V le_rfl
    change Function.Bijective (fun r : Γ(X,V) => r • N.presheaf.map j.op b) at hB
    rw [hb] at hB
    exact ⟨V,hVU,hxV,b,hB⟩
  let m := tensorSheafificationComparison D N
  let _ : IsIso m := isIso_tensorSheafificationComparison D N hBasis
  exact ⟨TauCeti.SheafOfModules.tensorProductIso X.sheaf D.sheaf N ≪≫ asIso m ≪≫ e⟩

end EPI.ActualNativeRegularProductNormalLine
