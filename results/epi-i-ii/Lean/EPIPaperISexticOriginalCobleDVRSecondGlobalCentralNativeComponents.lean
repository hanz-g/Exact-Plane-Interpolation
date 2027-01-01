import EPIPaperISexticOriginalCobleDVRSecondGlobalCentralNativeChart
import EPIPaperISexticOriginalCobleDVRSecondGlobalExceptionalPowerCharts
import EPIPaperICobleSecondCoefficientCutComponents

/-! On each of the two original charts of an actual ordered centre
pair, read the central ideal in the global scheme, not solely in a
model ring. The g chart has the W ideal and the exact old quotient
kernel; the τ chart is entirely W as a scheme. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev Wι := originalCobleDVRSecondGlobalWToSecond K v
private abbrev Cι := originalCobleDVRSecondCentralToGlobal K v

private abbrev specIdeal (B : CommRingCat.{u}) (D : Ideal B) : (Spec B).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (D.map (Scheme.ΓSpecIso B).inv.hom)

private theorem specIdeal_inf (B : CommRingCat.{u}) (D E : Ideal B) :
    specIdeal B (D ⊓ E) = specIdeal B D ⊓ specIdeal B E := by
  let e := (Scheme.ΓSpecIso B).symm.commRingCatIsoToRingEquiv
  have hMap :
      (D ⊓ E).map (Scheme.ΓSpecIso B).inv.hom =
        D.map (Scheme.ΓSpecIso B).inv.hom ⊓ E.map (Scheme.ΓSpecIso B).inv.hom := by
    exact (Ideal.comap_symm (I := D ⊓ E) e).symm.trans
      ((Ideal.comap_inf D E (Scheme.ΓSpecIso B).hom.hom).trans
        (congrArg₂ (· ⊓ ·) (Ideal.comap_symm (I := D) e) (Ideal.comap_symm (I := E) e)))
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply]
  change (specIdeal B (D ⊓ E)).ideal ⟨⊤, isAffineOpen_top _⟩ =
    (specIdeal B D).ideal ⟨⊤, isAffineOpen_top _⟩ ⊓ (specIdeal B E).ideal ⟨⊤, isAffineOpen_top _⟩
  have hTop (L : Ideal B) :
      (specIdeal B L).ideal ⟨⊤, isAffineOpen_top _⟩ = L.map (Scheme.ΓSpecIso B).inv.hom := by
    rw [← Scheme.IdealSheafData.equivOfIsAffine_apply]
    change Scheme.IdealSheafData.equivOfIsAffine (Scheme.IdealSheafData.ofIdealTop _) = _
    rw [← Scheme.IdealSheafData.equivOfIsAffine_symm_apply, OrderRingIso.apply_symm_apply]
  exact (hTop _).trans (hMap.trans (congrArg₂ (· ⊓ ·) (hTop D).symm (hTop E).symm))

theorem originalCobleDVRSecondGlobalW_ideal_on_degreeOne
    (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) :
    (Wι K v).ker.comap (originalCobleDVRSecondGlobalDegreeOneArrow K v U t) =
      specIdeal (CommRingCat.of (actualReesChart (J K v U) t)) (nativeExceptionalIdeal (J K v U) t) := by
  let I := J K v U
  let B := CommRingCat.of (actualReesChart I t)
  let a := ambientNativeChartArrow I t
  let j := originalCobleDVRSecondGlobalReesChart K v U
  let EW := (Wι K v).ker
  have h : EW.comap j = nativeExceptionalIdealSheaf I :=
    (congrArg (fun L : (OriginalCobleDVRSecondGlobalRees K v).IdealSheafData => L.comap j)
      (originalCobleDVRSecondGlobalW_same_kernel K v)).trans
      (originalCobleDVRSecondGlobalExceptionalIdeal_on_native_affine K v U)
  have hW : (nativeExceptionalIdealSheaf I).comap a = specIdeal B (nativeExceptionalIdeal I t) := by
    have h₀ : nativeChartPowerIdeal I t 1 = nativeExceptionalIdeal I t := by
      let b : B := algebraMap Γ(F K v,U.val) B t.val
      exact (actualReesChart_power_principal I t 1).trans
        (congrArg (fun c : B => Ideal.span (Set.singleton c)) (pow_one b))
    have h₁ : (nativeExceptionalIdealSheaf I).comap a = specIdeal B (nativeChartPowerIdeal I t 1) := by
      simpa only [pow_one] using (nativeExceptionalIdealPowerSheaf_chart I t 1)
    exact h₁.trans (congrArg (specIdeal B) h₀)
  exact (Scheme.IdealSheafData.comap_comp EW a j).trans
    ((congrArg (fun D => D.comap a) h).trans hW)

theorem originalCobleDVRSecondGlobalCentral_on_tau_chart_eq_W
    (U : (F K v).affineOpens) (tτ : actualReesIndex (J K v U))
    (hτ : tτ.val = originalCobleDVRSecondAffineTau K v U) :
    (Cι K v).ker.comap (originalCobleDVRSecondGlobalDegreeOneArrow K v U tτ) =
      (Wι K v).ker.comap (originalCobleDVRSecondGlobalDegreeOneArrow K v U tτ) := by
  let B := CommRingCat.of (actualReesChart (J K v U) tτ)
  have h : originalCobleDVRSecondGlobalDegreeOneCoeff K v U tτ (PowerSeries.X : PowerSeries K) =
      algebraMap Γ(F K v,U.val) B tτ.val :=
    congrArg (algebraMap Γ(F K v,U.val) B) hτ.symm
  exact (originalCobleDVRSecondGlobalCentral_ideal_on_degreeOne K v U tτ).trans
    ((congrArg (fun b : B => specIdeal B (Ideal.span (Set.singleton b))) h).trans
      (originalCobleDVRSecondGlobalW_ideal_on_degreeOne K v U tτ).symm)

/-- The actual Cartier exceptional ideal intersected with the actual
native old quotient kernel is precisely the central-fibre ideal on
the g chart, with no radical or reduction substituted. -/
theorem originalCobleDVRSecondGlobalCentral_on_g_chart_intersection
    (U : (F K v).affineOpens) (tg tτ : actualReesIndex (J K v U))
    (hD : IsDomain Γ(F K v,U.val))
    (hτ : tτ.val = originalCobleDVRSecondAffineTau K v U)
    (hI : J K v U = seamPairIdeal tg.val tτ.val)
    (hReg : ∀ y : Γ(F K v,U.val),
      tτ.val * y ∈ Ideal.span (Set.singleton tg.val) → y ∈ Ideal.span (Set.singleton tg.val))
    {Aold : CommRingCat.{u}}
    (φ : CommRingCat.of (actualReesChart (J K v U) tg) ⟶ Aold)
    (hφ : RingHom.ker φ.hom = Ideal.span (Set.singleton (reesChartRatio (J K v U) tg tτ))) :
    (Wι K v).ker.comap (originalCobleDVRSecondGlobalDegreeOneArrow K v U tg) ⊓ (Spec.map φ).ker =
      (Cι K v).ker.comap (originalCobleDVRSecondGlobalDegreeOneArrow K v U tg) := by
  let A := Γ(F K v,U.val)
  let _ : IsDomain A := hD
  let I := J K v U
  let B := CommRingCat.of (actualReesChart I tg)
  let H := nativeExceptionalIdeal I tg
  let L := Ideal.span (Set.singleton (reesChartRatio I tg tτ))
  let c := originalCobleDVRSecondGlobalDegreeOneCoeff K v U tg (PowerSeries.X : PowerSeries K)
  obtain ⟨E,_,hX⟩ := nativeExceptionalChart_polynomial_of_actualPair I tg.val tτ.val hI tg tτ rfl rfl hReg
  have hR : H ⊓ L = Ideal.span (Set.singleton c) :=
    (nativeSecondCoefficientCut_components I tg tτ E hX).trans
      (congrArg (fun b : B => Ideal.span (Set.singleton b)) (congrArg (algebraMap A B) hτ))
  have hW := originalCobleDVRSecondGlobalW_ideal_on_degreeOne K v U tg
  have hL : (Spec.map φ).ker = specIdeal B L :=
    (Scheme.Hom.ker_Spec_map φ).trans (congrArg (specIdeal B) hφ)
  have hC : (Cι K v).ker.comap (originalCobleDVRSecondGlobalDegreeOneArrow K v U tg) =
      specIdeal B (Ideal.span (Set.singleton c)) :=
    originalCobleDVRSecondGlobalCentral_ideal_on_degreeOne K v U tg
  exact (congrArg₂ (· ⊓ ·) hW hL).trans
    ((specIdeal_inf B H L).symm.trans ((congrArg (specIdeal B) hR).trans hC.symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
