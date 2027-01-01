import EPIPaperISexticOriginalCobleDVRSecondGlobalNativeExceptionalGenerator

/-! The named regular original global W-power generator has exactly
the native t^q coordinate on its actual affine chart arrow. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev S (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  CommRingCat.of (actualReesChart (I K v U) t)
private abbrev V (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalPrincipalOpen K v U t
private abbrev n (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  ambientNativeChartArrow (I K v U) t
private abbrev a (U : (F K v).affineOpens) := originalCobleDVRSecondGlobalReesChart K v U

theorem originalCobleDVRSecondGlobalNativeDegreeOne_maps_into_principal_open
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :
    (⊤ : (Spec (S K v U t)).Opens) ≤ (n K v U t ≫ a K v U) ⁻¹ᵁ (V K v U t).val := by
  let J := I K v U
  let N := n K v U t
  let P := a K v U
  let _ : IsOpenImmersion N := nativeAmbientChart_isOpenImmersion J t
  let _ : IsOpenImmersion P := originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v U
  let T := nativeExceptionalPowerActualChartOpen J t
  have hP : T ≤ P ⁻¹ᵁ (V K v U t).val := (P.preimage_image_eq T).ge
  have hN : (⊤ : (Spec (S K v U t)).Opens) ≤ N ⁻¹ᵁ T := (N.preimage_image_eq ⊤).ge
  exact hN.trans ((Opens.map N.base).map (homOfLE hP)).le

theorem originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator_readback
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (q : ℕ)
    (h : (⊤ : (Spec (S K v U t)).Opens) ≤ (n K v U t ≫ a K v U) ⁻¹ᵁ (V K v U t).val) :
    (Scheme.ΓSpecIso (S K v U t)).hom
      ((n K v U t ≫ a K v U).appLE (V K v U t).val ⊤ h
        (originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator K v U t q)) =
      ((algebraMap Γ(F K v,U.val) (actualReesChart (I K v U) t) t.val)^q) := by
  let J := I K v U
  let N := n K v U t
  let P := a K v U
  let _ : IsOpenImmersion N := nativeAmbientChart_isOpenImmersion J t
  let _ : IsOpenImmersion P := originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v U
  let T := nativeExceptionalPowerActualChartOpen J t
  let Q := V K v U t
  let e := nativeExceptionalPowerActualChartReadback J t
  let f := P.appIso T
  let E := Scheme.ΓSpecIso (S K v U t)
  let g := originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator K v U t q
  let d := ((algebraMap Γ(F K v,U.val) (actualReesChart J t) t.val)^q)
  have hP : T ≤ P ⁻¹ᵁ Q.val := (P.preimage_image_eq T).ge
  have hN : (⊤ : (Spec (S K v U t)).Opens) ≤ N ⁻¹ᵁ T := (N.preimage_image_eq ⊤).ge
  have hf : f.hom ≫ (N.appIso ⊤).hom = (N ≫ P).appLE Q.val ⊤ h :=
    (congrArg₂ (· ≫ ·) (P.appIso_hom' T) (N.appIso_hom' ⊤)).trans
      (Scheme.Hom.appLE_comp_appLE N P Q.val T ⊤ hP hN)
  have H : E.hom ((N ≫ P).appLE Q.val ⊤ h g) = e.hom (f.hom g) :=
    congrArg E.hom (ConcreteCategory.congr_hom hf.symm g)
  have hd : f.hom g = e.inv d := f.inv_hom_id_apply (e.inv d)
  exact H.trans ((congrArg e.hom hd).trans (e.inv_hom_id_apply d))

end EPIPaperISexticProj.E0AlgebraicSpecialization
