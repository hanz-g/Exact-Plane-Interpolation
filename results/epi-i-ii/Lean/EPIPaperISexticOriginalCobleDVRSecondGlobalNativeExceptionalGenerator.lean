import EPIPaperISexticOriginalCobleDVRSecondGlobalPowerPrincipalChart

/-! Name the exact regular generator in the already proved original
global W-power atlas. An unnamed regular generator is insufficient
for comparing the two literal native charts. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev W := (originalCobleDVRSecondGlobalExceptionalInclusion K v).ker
private abbrev V (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalPrincipalOpen K v U t

def originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) (q : ℕ) :
    Γ(X K v,(V K v U t).val) := by
  let a := originalCobleDVRSecondGlobalReesChart K v U
  let _ : IsOpenImmersion a := originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v U
  let T := nativeExceptionalPowerActualChartOpen (I K v U) t
  let e : Γ(X K v,(V K v U t).val) ≅ _ := a.appIso T
  exact e.inv ((nativeExceptionalPowerActualChartReadback (I K v U) t).inv
    ((algebraMap Γ(F K v,U.val) (actualReesChart (I K v U) t) t.val)^q))

theorem originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator_principal
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U))
    (hD : IsDomain Γ(F K v,U.val)) (q : ℕ) :
    let c := originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator K v U t q
    IsRegular c ∧ ((W K v)^q).ideal (V K v U t) = Ideal.span (Set.singleton c) := by
  let A := Γ(F K v,U.val)
  let _ : IsDomain A := hD
  let J := I K v U
  let Y := OriginalCobleDVRSecondNativeAffineRees K v U
  let a : Y ⟶ X K v := originalCobleDVRSecondGlobalReesChart K v U
  let _ : IsOpenImmersion a := originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v U
  let T : Y.Opens := nativeExceptionalPowerActualChartOpen J t
  let n := ambientNativeChartArrow J t
  have hT : T = n.opensRange := n.image_top_eq_opensRange
  let Tₐ : Y.affineOpens := ⟨T,hT.symm ▸ isAffineOpen_opensRange n⟩
  let Z := V K v U t
  let e : Γ(X K v,Z.val) ≅ Γ(Y,T) := a.appIso T
  let z : Γ(Y,T) := (nativeExceptionalPowerActualChartReadback J t).inv
    ((algebraMap A (actualReesChart J t) t.val)^q)
  let D := (W K v)^q
  let N := nativeExceptionalIdealSheaf J ^ q
  obtain ⟨hz,hN⟩ := nativeExceptionalPower_actualOpen_regularPrincipal J t q
  have hN' : N.ideal Tₐ = Ideal.span (Set.singleton z) :=
    (Scheme.IdealSheafData.sections_eq_ideal N Tₐ).symm.trans hN
  have hDN : D.comap a = N := originalCobleDVRSecondGlobalExceptionalPower_on_native_affine K v U q
  have hZ : (D.ideal Z).comap e.inv.hom = Ideal.span (Set.singleton z) :=
    (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion D a Tₐ).symm.trans
      ((congrArg (fun Q : Y.IdealSheafData => Q.ideal Tₐ) hDN).trans hN')
  have hs : Function.Surjective e.inv.hom := (ConcreteCategory.bijective_of_isIso e.inv).2
  change IsRegular (e.inv z) ∧ D.ideal Z = Ideal.span (Set.singleton (e.inv z))
  refine ⟨EPIPaperISexticProj.E0AlgebraicSpecialization.openReadback_regular e hz,?_⟩
  exact (Ideal.map_comap_of_surjective e.inv.hom hs (D.ideal Z)).symm.trans
    ((congrArg (Ideal.map e.inv.hom) hZ).trans
      ((Ideal.map_span e.inv.hom (Set.singleton z)).trans
        (congrArg Ideal.span (Set.image_singleton : e.inv.hom '' Set.singleton z = Set.singleton (e.inv z)))))

end EPIPaperISexticProj.E0AlgebraicSpecialization
