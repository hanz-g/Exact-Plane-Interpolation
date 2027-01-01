import EPIPaperISexticOriginalCobleDVRSecondGlobalAmbientNativeRestriction
import EPIPaperISexticOriginalCobleDVRSecondGlobalAmbientNativePowerOverlap
import EPIActualAffineOpenSpecRingRead

/-! The named original W-power generator has the same section after
restriction to a smaller first-affine native principal chart with the
literal restricted index. Compare its actual readbacks in the same
codomain Spec ring before any restriction to W. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev a (U : (F K v).affineOpens) := originalCobleDVRSecondGlobalReesChart K v U
private abbrev n (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  ambientNativeChartArrow (I K v U) t
private abbrev b (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalDegreeOneArrow K v U t
private abbrev P (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
private abbrev S (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  CommRingCat.of (actualReesChart (I K v U) t)
private abbrev ρ {U V : (F K v).affineOpens} (h : V ≤ U) :=
  (originalCobleDVRSecondAffineRestriction K v h).hom
attribute [local instance] originalCobleDVRSecondGlobalReesChart_isOpenImmersion


open EPI.ActualAffineOpenSpecRingRead
private abbrev g (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (q : ℕ) :=
  originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator K v U t q

theorem original_Coble_DVR_second_native_restriction_power_coordinate
    {U V : (F K v).affineOpens} (h : V ≤ U)
    (t : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V))
    (hs : ρ K v h t.val = s.val) (q : ℕ) :
    originalCobleDVRSecondGlobalAmbientNativeRestrictionMap K v h t s hs
      ((algebraMap Γ(F K v,U.val) (actualReesChart (I K v U) t) t.val)^q) =
      ((algebraMap Γ(F K v,V.val) (actualReesChart (I K v V) s) s.val)^q) := by
  let ψ := originalCobleDVRSecondGlobalAmbientNativeRestrictionMap K v h t s hs
  exact (map_pow ψ.hom _ q).trans
    (congrArg (fun z : S K v V s => z^q)
      ((nativeReesChartRestriction_coeff (ρ K v h) (I K v U) (I K v V)
        (originalCobleDVRSecondCentre_restriction_eq K v h).le t s hs t.val).trans
      (congrArg (algebraMap Γ(F K v,V.val) (actualReesChart (I K v V) s)) hs)))

set_option maxRecDepth 1600 in
theorem original_Coble_DVR_second_global_native_power_generator_restrict
    {U V : (F K v).affineOpens} (h : V ≤ U)
    (t : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V))
    (hs : ρ K v h t.val = s.val) (q : ℕ) :
    let l := original_Coble_DVR_second_global_principal_open_restriction_le K v h t s hs
    (X K v).presheaf.map (homOfLE l).op (g K v U t q) = g K v V s q := by
  let T := P K v V s
  let H := P K v U t
  let l := original_Coble_DVR_second_global_principal_open_restriction_le K v h t s hs
  let f := b K v V s
  let ψ := originalCobleDVRSecondGlobalAmbientNativeRestrictionMap K v h t s hs
  let f' := Spec.map ψ ≫ b K v U t
  let hT := originalCobleDVRSecondGlobalNativeDegreeOne_maps_into_principal_open K v V s
  let hH : (⊤ : (Spec (S K v V s)).Opens) ≤ f ⁻¹ᵁ H :=
    hT.trans (f.preimage_mono l)
  have he : f = f' := original_Coble_DVR_second_global_ambient_native_restriction_square K v h t s hs
  let hH' : (⊤ : (Spec (S K v V s)).Opens) ≤ f' ⁻¹ᵁ H :=
    (congrArg (fun j : Spec (S K v V s) ⟶ X K v => (⊤ : (Spec (S K v V s)).Opens) ≤ j ⁻¹ᵁ H) he).mp hH
  let E := Scheme.ΓSpecIso (S K v V s)
  let e := actualAffineOpenSpecRead f T
    (original_Coble_DVR_second_global_principal_open_is_native_range K v V s).symm hT
  apply e.injective
  have hres := ConcreteCategory.congr_hom (f.map_appLE hT (homOfLE l).op) (g K v U t q)
  have hmap := ConcreteCategory.congr_hom (Scheme.Hom.congr_appLE _ he H ⊤ hH hH') (g K v U t q)
  change E.hom (f.appLE T ⊤ hT ((X K v).presheaf.map (homOfLE l).op (g K v U t q))) =
    E.hom (f.appLE T ⊤ hT (g K v V s q))
  exact (congrArg E.hom (hres.trans hmap)).trans
    ((originalCobleDVRSecondGlobalNativePower_readback_after_spec_map K v U t q ψ hH').trans
      ((original_Coble_DVR_second_native_restriction_power_coordinate K v h t s hs q).trans
        (originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator_readback K v V s q hT).symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
