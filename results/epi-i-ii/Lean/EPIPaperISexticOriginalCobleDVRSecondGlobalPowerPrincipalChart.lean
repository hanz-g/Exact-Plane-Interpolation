import EPIPaperISexticOriginalCobleDVRSecondGlobalExceptionalPowerCharts
import EPIPaperICobleSecondNativeExceptionalPowerActualOpenSections
import EPIPaperICobleSecondNativeExceptionalPowerChartSectionMembership

/-! Pull actual global exceptional powers back to their actual native
affine pieces and then read their regular principal equations on the
image opens in the same glued global second Rees. No assertion about
closed pullback of an ideal module is made by this packet. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry

universe u

theorem openReadback_regular {A B : CommRingCat.{u}} (E : A ≅ B)
    {x : B} (hx : IsRegular x) : IsRegular (E.inv x) := by
  apply (Commute.isRegular_iff (fun r => mul_comm (E.inv x) r)).mpr
  intro a b h
  apply (ConcreteCategory.bijective_of_isIso E.hom).1
  apply hx.left
  have he : E.hom (E.inv x) = x := E.inv_hom_id_apply x
  have hh := congrArg (fun z : A => E.hom z) h
  rw [map_mul, map_mul, he] at hh
  exact hh

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev B := OriginalCobleDVRSecondGlobalRees K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U

theorem originalCobleDVRSecondGlobalReesChart_isOpenImmersion (U : (F K v).affineOpens) :
    IsOpenImmersion (originalCobleDVRSecondGlobalReesChart K v U) :=
  MorphismProperty.of_isPullback (originalCobleDVRSecondGlobalReesChart_cartesian K v U)
    (inferInstance : IsOpenImmersion U.val.ι)

private theorem native_power_open_isAffine {A : Type u} [CommRing A] (I : Ideal A)
    (t : actualReesIndex I) : IsAffineOpen (nativeExceptionalPowerActualChartOpen I t) := by
  let j := ambientNativeChartArrow I t
  have he : nativeExceptionalPowerActualChartOpen I t = j.opensRange :=
    j.image_top_eq_opensRange
  exact he.symm ▸ isAffineOpen_opensRange j

def originalCobleDVRSecondGlobalPrincipalOpen (U : (F K v).affineOpens)
    (t : actualReesIndex (J K v U)) : (B K v).affineOpens := by
  let a := originalCobleDVRSecondGlobalReesChart K v U
  let _ : IsOpenImmersion a := originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v U
  let T := nativeExceptionalPowerActualChartOpen (J K v U) t
  exact ⟨a ''ᵁ T,(native_power_open_isAffine (J K v U) t).image_of_isOpenImmersion a⟩

theorem originalCobleDVRSecondGlobalExceptionalPower_regularPrincipal_on_chart
    (U : (F K v).affineOpens) (t : actualReesIndex (J K v U))
    (hD : IsDomain Γ(F K v,U.val)) (q : ℕ) :
    let V := originalCobleDVRSecondGlobalPrincipalOpen K v U t
    ∃ c : Γ(B K v,V.val), IsRegular c ∧
      (((originalCobleDVRSecondGlobalExceptionalInclusion K v).ker) ^ q).ideal V =
        Ideal.span (Set.singleton c) := by
  let A := Γ(F K v,U.val)
  let _ : IsDomain A := hD
  let I := J K v U
  let Y := OriginalCobleDVRSecondNativeAffineRees K v U
  let a : Y ⟶ B K v := originalCobleDVRSecondGlobalReesChart K v U
  let _ : IsOpenImmersion a := originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v U
  let T : Y.Opens := nativeExceptionalPowerActualChartOpen I t
  let Tₐ : Y.affineOpens := ⟨T,native_power_open_isAffine I t⟩
  let V := originalCobleDVRSecondGlobalPrincipalOpen K v U t
  let E : Γ(B K v,V.val) ≅ Γ(Y,T) := a.appIso T
  let D := ((originalCobleDVRSecondGlobalExceptionalInclusion K v).ker) ^ q
  let N := nativeExceptionalIdealSheaf I ^ q
  let z : Γ(Y,T) := (nativeExceptionalPowerActualChartReadback I t).inv
    ((algebraMap A (actualReesChart I t) t.val) ^ q)
  obtain ⟨hz,hN⟩ := nativeExceptionalPower_actualOpen_regularPrincipal I t q
  have hN' : N.ideal Tₐ = Ideal.span (Set.singleton z) :=
    (Scheme.IdealSheafData.sections_eq_ideal N Tₐ).symm.trans hN
  have hDN : D.comap a = N :=
    originalCobleDVRSecondGlobalExceptionalPower_on_native_affine K v U q
  have hV : (D.ideal V).comap E.inv.hom = Ideal.span (Set.singleton z) :=
    (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion D a Tₐ).symm.trans
      ((congrArg (fun Q : Y.IdealSheafData => Q.ideal Tₐ) hDN).trans hN')
  have hs : Function.Surjective E.inv.hom := (ConcreteCategory.bijective_of_isIso E.inv).2
  refine ⟨E.inv z,openReadback_regular E hz,?_⟩
  calc
    D.ideal V = ((D.ideal V).comap E.inv.hom).map E.inv.hom :=
      (Ideal.map_comap_of_surjective E.inv.hom hs (D.ideal V)).symm
    _ = (Ideal.span (Set.singleton z)).map E.inv.hom :=
      congrArg (fun Q => Q.map E.inv.hom) hV
    _ = Ideal.span (Set.singleton (E.inv z)) :=
      (Ideal.map_span E.inv.hom (Set.singleton z)).trans
        (congrArg Ideal.span (Set.image_singleton : E.inv.hom '' Set.singleton z = Set.singleton (E.inv z)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
