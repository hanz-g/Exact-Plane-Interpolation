import EPIPaperISexticOriginalCobleDVRShiftedRadialResidualOnSections
import EPIPaperISexticOriginalCobleDVRShiftedRadialFrame

/-! The moving residual and the first exceptional divisor use the *same*
normalized radius. The two ways of reading sections on the physical
selected first-family chart are related by actual open-immersion composition. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center separator)
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleDVRSelectedFirstLeft_openImmersion
universe u

private theorem actual_double_open_appLE {X Y Z : Scheme.{u}}
    (a : X ⟶ Y) (f : Y ⟶ Z) [IsOpenImmersion a] [IsOpenImmersion f]
    (U : Z.Opens) (h : U = f ''ᵁ (a ''ᵁ (⊤ : X.Opens)))
    (h' : ⊤ ≤ (a ≫ f) ⁻¹ᵁ U) :
    (eqToIso (congrArg (fun W : Z.Opens => Γ(Z,W)) h)).hom ≫
      (f.appIso (a ''ᵁ (⊤ : X.Opens))).hom ≫ (a.appIso (⊤ : X.Opens)).hom =
      (a ≫ f).appLE U ⊤ h' := by
  subst U
  rw [show (eqToIso (congrArg (fun W : Z.Opens => Γ(Z,W)) rfl)).hom = 𝟙 _ from rfl,
    Category.id_comp, f.appIso_hom' (a ''ᵁ (⊤ : X.Opens)), a.appIso_hom' (⊤ : X.Opens)]
  exact Scheme.Hom.appLE_comp_appLE a f _ _ _ _ _

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev G := reesAlgebra.grade (J K v)
private abbrev j := originalCobleDVRFirstLeft K v
private abbrev T := reesAlgebra (J K v)

private def matchNativeDenom (d : T K v) (q : actualReesIndex (J K v))
    (h : d = actualReesMonomial (J K v) q) :
    Away (G K v) d ≃+* actualReesChart (J K v) q := by
  subst d
  exact RingEquiv.refl _

private theorem matchNativeSections
    (d : T K v) (q : actualReesIndex (J K v)) (h : d = actualReesMonomial (J K v) q)
    (hd : d ∈ G K v 1) (U : (Y K v).affineOpens)
    (hU : U.val = j K v ''ᵁ Proj.basicOpen (G K v) d)
    (hQ : U.val = j K v ''ᵁ nativeExceptionalPowerActualChartOpen (J K v) q)
    (x : Γ(Y K v,U.val)) :
    matchNativeDenom K v d q h (recoveredCobleDVRNativeSelectedSectionsEquiv K v d hd U hU x) =
      ((eqToIso (congrArg (fun V : (Y K v).Opens => Γ(Y K v,V)) hQ)).hom ≫
        ((j K v).appIso (nativeExceptionalPowerActualChartOpen (J K v) q)).hom ≫
          (nativeExceptionalPowerActualChartReadback (J K v) q).hom) x := by
  subst d
  let a := ambientNativeChartArrow (J K v) q
  let b := j K v
  let _ : IsOpenImmersion b := originalCobleDVRSelectedFirstLeft_openImmersion K v
  let _ : IsOpenImmersion a := by
    change IsOpenImmersion (Proj.awayι (G K v) (actualReesMonomial (J K v) q) hd Nat.zero_lt_one)
    infer_instance
  let B := CommRingCat.of (actualReesChart (J K v) q)
  let e := Scheme.ΓSpecIso B
  have ht : ⊤ ≤ (a ≫ b) ⁻¹ᵁ U.val :=
    recoveredCobleDVRNativeSelectedChart_top_le K v (actualReesMonomial (J K v) q) hd U hU
  have hcomp := actual_double_open_appLE a b U.val hQ ht
  have hread : (a ≫ b).appLE U.val ⊤ ht ≫ e.hom =
      (eqToIso (congrArg (fun V : (Y K v).Opens => Γ(Y K v,V)) hQ)).hom ≫
        (b.appIso (nativeExceptionalPowerActualChartOpen (J K v) q)).hom ≫
          (nativeExceptionalPowerActualChartReadback (J K v) q).hom := by
    let A₁ := (eqToIso (congrArg (fun V : (Y K v).Opens => Γ(Y K v,V)) hQ)).hom
    let B₁ := (b.appIso (nativeExceptionalPowerActualChartOpen (J K v) q)).hom
    let C₁ := (a.appIso (⊤ : (Spec B).Opens)).hom
    have h₁ : A₁ ≫ B₁ ≫ C₁ = (a ≫ b).appLE U.val ⊤ ht := hcomp
    have h₂ : C₁ ≫ e.hom = (nativeExceptionalPowerActualChartReadback (J K v) q).hom := rfl
    exact (congrArg (fun z => z ≫ e.hom) h₁.symm).trans
      ((Category.assoc A₁ (B₁ ≫ C₁) e.hom).trans
        ((congrArg (fun z => A₁ ≫ z) (Category.assoc B₁ C₁ e.hom)).trans
          (congrArg (fun z => A₁ ≫ B₁ ≫ z) h₂)))
  change recoveredCobleDVRNativeSelectedSectionsEquiv K v (actualReesMonomial (J K v) q) hd U hU x = _
  rw [recoveredCobleDVRNativeSelectedSections_apply]
  exact ConcreteCategory.congr_hom hread x

theorem originalCobleDVRShiftedRadialSectionU_is_physical_radius (i : Fin 10) (c : K) :
    originalCobleDVRShiftedRadialSectionU K v i c = originalCobleDVRShiftedRadialU K v i c := by
  let q := originalCobleDVRShiftedRadialChartIndex K v i c
  let t := originalCobleDVRShiftedRadialIndex K v i c
  let s := separator (originalCobleDVRMarkedArc K v) i
  let d := originalCobleDVRSelectedReesDenominator K v t s
  let U := originalCobleDVRShiftedRadialOpen K v i c
  let h := original_coble_selected_denom_is_its_radius_index K v t s
    (original_coble_DVR_actual_separator_nonzero K v i)
  let hQ := original_coble_selected_radius_chart_open K v t s
    (original_coble_DVR_actual_separator_nonzero K v i)
  let hd := originalCobleDVRSelectedReesDenominator_degree K v t s
  let E := originalCobleDVRSelectedSectionsEquiv K v t s U rfl
  let G' := originalCobleDVRShiftedRadialSectionsIso K v i c
  let E' := originalCobleDVRShiftedSelectedRingEquiv K v i c
  let u := originalCobleDVRShiftedRadialSectionU K v i c
  have he (z : Γ(Y K v,U.val)) : matchNativeDenom K v d q h (E z) = G'.hom z := by
    exact matchNativeSections K v d q h hd U rfl hQ z
  have hE' : E' (E u) = u := by
    change G'.inv (matchNativeDenom K v d q h (E u)) = u
    exact (congrArg G'.inv (he u)).trans (ConcreteCategory.congr_hom G'.hom_inv_id u)
  have hU : E u = originalCobleDVRShiftedSelectedNativeU K v i c :=
    originalCobleDVRShiftedRadialSectionU_native_readback K v i c
  exact hE'.symm.trans ((congrArg E' hU).trans (E'.apply_symm_apply _))

theorem originalCobleDVRShiftedResidual_radius_generates_actual_first_exceptional (i : Fin 10) (c : K) :
    (originalCobleDVRFirstMarkedExceptionalIdeal K v).ideal (originalCobleDVRShiftedRadialOpen K v i c) =
      Ideal.span (Set.singleton (originalCobleDVRShiftedRadialSectionU K v i c)) :=
  (original_Coble_actual_shifted_radius_generates_first_exceptional K v i c).trans
    (congrArg (fun u => Ideal.span (Set.singleton u))
      (originalCobleDVRShiftedRadialSectionU_is_physical_radius K v i c).symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
