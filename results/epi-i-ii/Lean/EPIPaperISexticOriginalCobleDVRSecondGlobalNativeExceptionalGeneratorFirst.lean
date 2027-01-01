import EPIPaperISexticOriginalCobleDVRSecondGlobalNativeFirstCoefficient

/-! The literal raw second-family target generator on an actual
principal chart is the actual projected first center element to
power q. This identifies native generators before old specialization. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U

theorem originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator_is_first_power
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (q : ℕ) :
    let p := originalCobleDVRSecondGlobalProjection K v
    let V := (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
    let h := original_Coble_second_principal_chart_over_actual_first_affine K v U t
    originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator K v U t q =
      (p.appLE U.val V h t.val)^q := by
  let J := I K v U
  let p := originalCobleDVRSecondGlobalProjection K v
  let V := (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
  let h := original_Coble_second_principal_chart_over_actual_first_affine K v U t
  let N := ambientNativeChartArrow J t
  let a := originalCobleDVRSecondGlobalReesChart K v U
  let j := N ≫ a
  let T := nativeExceptionalPowerActualChartOpen J t
  let B := CommRingCat.of (actualReesChart J t)
  let E := Scheme.ΓSpecIso B
  let _ : IsOpenImmersion N := nativeAmbientChart_isOpenImmersion J t
  let _ : IsOpenImmersion a := originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v U
  let hJ : (⊤ : (Spec B).Opens) ≤ j ⁻¹ᵁ V :=
    originalCobleDVRSecondGlobalNativeDegreeOne_maps_into_principal_open K v U t
  let hP : T ≤ a ⁻¹ᵁ V := (a.preimage_image_eq T).ge
  let hN : (⊤ : (Spec B).Opens) ≤ N ⁻¹ᵁ T := (N.preimage_image_eq ⊤).ge
  have he : (a.appIso T).hom ≫ (N.appIso ⊤).hom = j.appLE V ⊤ hJ :=
    (congrArg₂ (· ≫ ·) (a.appIso_hom' T) (N.appIso_hom' ⊤)).trans
      (Scheme.Hom.appLE_comp_appLE N a V T ⊤ hP hN)
  have hInj : Function.Injective (j.appLE V ⊤ hJ) := by
    have h₀ : Function.Injective ((a.appIso T).hom ≫ (N.appIso ⊤).hom) :=
      (ConcreteCategory.bijective_of_isIso (N.appIso ⊤).hom).injective.comp
        (ConcreteCategory.bijective_of_isIso (a.appIso T).hom).injective
    exact he ▸ h₀
  let hU : (⊤ : (Spec B).Opens) ≤ (j ≫ p) ⁻¹ᵁ U.val := by
    exact hJ.trans ((Opens.map j.base).map (homOfLE h)).le
  have hComp : p.appLE U.val V h ≫ j.appLE V ⊤ hJ = (j ≫ p).appLE U.val ⊤ hU :=
    Scheme.Hom.appLE_comp_appLE j p U.val V ⊤ h hJ
  have hs : E.hom (j.appLE V ⊤ hJ (p.appLE U.val V h t.val)) =
      algebraMap Γ(F K v,U.val) (actualReesChart J t) t.val :=
    (congrArg E.hom (ConcreteCategory.congr_hom hComp t.val)).trans
      (originalCobleDVRSecondGlobalDegreeOne_first_affine_coefficient K v U t hU t.val)
  have ht : E.hom (j.appLE V ⊤ hJ ((p.appLE U.val V h t.val)^q)) =
      (algebraMap Γ(F K v,U.val) (actualReesChart J t) t.val)^q := by
    exact (map_pow (E.hom.hom.comp (j.appLE V ⊤ hJ).hom)
      (p.appLE U.val V h t.val) q).trans (congrArg (·^q) hs)
  exact hInj ((ConcreteCategory.bijective_of_isIso E.hom).injective
    ((originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator_readback K v U t q hJ).trans ht.symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
