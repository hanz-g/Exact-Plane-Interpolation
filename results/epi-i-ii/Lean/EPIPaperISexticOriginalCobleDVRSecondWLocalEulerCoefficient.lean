import EPIPaperISexticOriginalCobleDVRSecondWLocalEulerProjection
import EPIPaperISexticOriginalCobleDVRSecondActualFieldScalar

/-! The constants used by the local Euler projection agree with
the existing original global W coefficient morphism. This is an
equality of the genuine pullback arrows, not merely of dimensions. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev p := originalCobleDVRFirstCoefficientProjection K v
private abbrev i := originalCobleDVRSecondCenterInclusion K v
private abbrev C := CommRingCat.ofHom (PowerSeries.C : K →+* PowerSeries K)
private abbrev R := CommRingCat.of (PowerSeries K)
private abbrev J := originalCobleDVRSecondCenter K v
private abbrev q := originalCobleDVRSecondGlobalWToGamma K v
private abbrev c := originalCobleDVRSecondGlobalWToCentral K v

theorem originalCobleDVRSecondCentreActualToK_from_original_first
    (U : (Y K v).affineOpens) :
    originalCobleDVRSecondCentreActualToK K v U =
      originalCobleDVRSecondCenterAffineChart K v U ≫ i K v ≫ p K v ≫ Spec.map (C K) := by
  let t := CommRingCat.ofHom (Ideal.Quotient.mk ((J K v).ideal U))
  let ψ := CommRingCat.ofHom (originalCobleDVRSecondAffineCoeff K v U)
  have hTop : (isAffineOpen_top (Spec (R K))).fromSpec =
      Spec.map (Scheme.ΓSpecIso (R K)).inv :=
    (IsAffineOpen.fromSpec_top (X := Spec (R K))).trans (Scheme.isoSpec_Spec_inv (R K))
  have hΨ : Spec.map ψ = U.property.fromSpec ≫ p K v := by
    change Spec.map ((Scheme.ΓSpecIso (R K)).inv ≫ (p K v).appLE ⊤ U.val le_top) = _
    calc
      _ = Spec.map ((p K v).appLE ⊤ U.val le_top) ≫ Spec.map (Scheme.ΓSpecIso (R K)).inv :=
        Spec.map_comp _ _
      _ = Spec.map ((p K v).appLE ⊤ U.val le_top) ≫ (isAffineOpen_top (Spec (R K))).fromSpec :=
        congrArg (fun z => Spec.map ((p K v).appLE ⊤ U.val le_top) ≫ z) hTop.symm
      _ = _ := IsAffineOpen.SpecMap_appLE_fromSpec (p K v) (isAffineOpen_top _) U.property le_top
  have ht := originalCobleDVRSecondCenterAffineChart_over_first K v U
  change Spec.map ((C K ≫ ψ) ≫ t) = _
  calc
    _ = Spec.map t ≫ Spec.map (C K ≫ ψ) := Spec.map_comp _ _
    _ = Spec.map t ≫ Spec.map ψ ≫ Spec.map (C K) :=
      congrArg (fun a => Spec.map t ≫ a) (Spec.map_comp _ _)
    _ = (Spec.map t ≫ U.property.fromSpec) ≫ p K v ≫ Spec.map (C K) := by
      rw [hΨ]
      simp only [Category.assoc]
    _ = (originalCobleDVRSecondCenterAffineChart K v U ≫ i K v) ≫ p K v ≫ Spec.map (C K) :=
      congrArg (fun f => f ≫ p K v ≫ Spec.map (C K)) ht.symm
    _ = _ := Category.assoc _ _ _

theorem originalCobleDVRSecondWActualToK_via_original_Gamma :
    originalCobleSecondWToK K v = q K v ≫ i K v ≫ p K v ≫ Spec.map (C K) := by
  let a := originalCobleActualStrictTransformInclusion K
  let j := originalCobleDVROldToFirst K v
  let g := originalCobleDVRSecondCentralToGlobal K v
  let F := originalCobleDVRSecondGlobalProjection K v
  let c₀ := c K v
  let r := originalCobleDVRSecondCentralToOld K v
  have h : ((c₀ ≫ g) ≫ F) = (q K v ≫ a) ≫ j := by
    have h₀ : g ≫ F = r ≫ j := (originalCobleDVRSecondCentralOverOld_cartesian K v).w
    have h₁ : c₀ ≫ r = q K v ≫ a :=
      (originalCobleDVRSecondGlobalWToCentral_over_Gamma_cartesian K v).w
    exact (Category.assoc c₀ g F).trans ((congrArg (fun b => c₀ ≫ b) h₀).trans
      ((Category.assoc c₀ r j).symm.trans (congrArg (fun b => b ≫ j) h₁)))
  calc
    _ = c₀ ≫ g ≫ originalCobleSecondFamilyToK K v :=
      congrArg (fun z => c₀ ≫ z) (originalCobleSecondCentralToGlobal_over_K K v).symm
    _ = ((c₀ ≫ g) ≫ F) ≫ p K v ≫ Spec.map (C K) := by
      change c₀ ≫ g ≫ ((F ≫ p K v) ≫ Spec.map (C K)) = _
      simp only [Category.assoc]
    _ = ((q K v ≫ a) ≫ j) ≫ p K v ≫ Spec.map (C K) :=
      congrArg (fun z => z ≫ p K v ≫ Spec.map (C K)) h
    _ = _ := by
      change ((q K v ≫ a) ≫ j) ≫ p K v ≫ Spec.map (C K) =
        q K v ≫ (a ≫ j) ≫ p K v ≫ Spec.map (C K)
      simp only [Category.assoc]

theorem originalCobleDVRSecondW_localEuler_coeff_is_actual_global_WToK
    (U : (Y K v).affineOpens) :
    pullback.fst (originalCobleDVRSecondCenterAffineChart K v U) (q K v) ≫
      originalCobleDVRSecondCentreActualToK K v U =
    pullback.snd (originalCobleDVRSecondCenterAffineChart K v U) (q K v) ≫ originalCobleSecondWToK K v := by
  let f := originalCobleDVRSecondCenterAffineChart K v U
  let a := pullback.fst f (q K v)
  let b := pullback.snd f (q K v)
  calc
    _ = a ≫ f ≫ i K v ≫ p K v ≫ Spec.map (C K) :=
      congrArg (fun z => a ≫ z) (originalCobleDVRSecondCentreActualToK_from_original_first K v U)
    _ = (a ≫ f) ≫ i K v ≫ p K v ≫ Spec.map (C K) := (Category.assoc _ _ _).symm
    _ = (b ≫ q K v) ≫ i K v ≫ p K v ≫ Spec.map (C K) :=
      congrArg (fun z => z ≫ i K v ≫ p K v ≫ Spec.map (C K)) (pullback.condition (f := f) (g := q K v))
    _ = b ≫ q K v ≫ i K v ≫ p K v ≫ Spec.map (C K) := Category.assoc _ _ _
    _ = _ := congrArg (fun z => b ≫ z) (originalCobleDVRSecondWActualToK_via_original_Gamma K v).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
