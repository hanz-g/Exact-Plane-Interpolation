import EPIPaperICobleSecondNativeExceptionalIdealPowerSheaf

/-! Sections on the genuine open images, rather than on a replacement
affine model. The generator at the image of the native chart is the
actual power of its exceptional coordinate under canonical readback. -/
noncomputable section

namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory BiranII
open scoped AlgebraicGeometry

universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t : actualReesIndex I)

abbrev nativeExceptionalPowerActualChartOpen : (Proj (reesAlgebra.grade I)).Opens :=
  ambientNativeChartArrow I t ''ᵁ (⊤ : (Spec (CommRingCat.of (actualReesChart I t))).Opens)

def nativeExceptionalPowerActualChartReadback :
    Γ(Proj (reesAlgebra.grade I), nativeExceptionalPowerActualChartOpen I t) ≅
      CommRingCat.of (actualReesChart I t) := by
  let j := ambientNativeChartArrow I t
  let _ : IsOpenImmersion j := by
    change IsOpenImmersion (Proj.awayι (reesAlgebra.grade I) (actualReesMonomial I t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.zero_lt_one)
    infer_instance
  exact j.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of (actualReesChart I t))

/-- The actual section ideal of the global power on the chart image is
the transported native chart power, with no sheaf-restriction API needed. -/
theorem nativeExceptionalPower_actualOpen_sections (n : ℕ) :
    (nativeExceptionalIdealSheaf I ^ n).sections (nativeExceptionalPowerActualChartOpen I t) =
      (nativeChartPowerIdeal I t n).map (nativeExceptionalPowerActualChartReadback I t).inv.hom := by
  let B := CommRingCat.of (actualReesChart I t)
  let X := Spec B
  let Y := Proj (reesAlgebra.grade I)
  let j : X ⟶ Y := ambientNativeChartArrow I t
  let _ : IsOpenImmersion j := by
    change IsOpenImmersion (Proj.awayι (reesAlgebra.grade I) (actualReesMonomial I t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.zero_lt_one)
    infer_instance
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  let V : Y.affineOpens := ⟨j ''ᵁ U.val, U.property.image_of_isOpenImmersion j⟩
  let E := j.appIso (⊤ : X.Opens)
  let D := nativeExceptionalIdealSheaf I ^ n
  let P := nativeChartPowerIdeal I t n
  let C := (Scheme.ΓSpecIso B).inv.hom
  have hTop : (D.comap j).sections (⊤ : X.Opens) = P.map C :=
    (congrArg (fun J : X.IdealSheafData => J.sections (⊤ : X.Opens))
      (nativeExceptionalIdealPowerSheaf_chart I t n)).trans
        (Scheme.IdealSheafData.sections_ofIdealTop_top (P.map C))
  have h : (D.sections V.val).comap E.inv.hom = P.map C :=
    ((congrArg (fun Q => Q.comap E.inv.hom)
      (Scheme.IdealSheafData.sections_eq_ideal D V)).trans
      (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion D j U).symm).trans
        ((Scheme.IdealSheafData.sections_eq_ideal (D.comap j) U).symm.trans hTop)
  have hSurj : Function.Surjective E.inv.hom := (ConcreteCategory.bijective_of_isIso E.inv).2
  change D.sections V.val = P.map (E.inv.hom.comp C)
  have h₁ : D.sections V.val = ((D.sections V.val).comap E.inv.hom).map E.inv.hom :=
    (Ideal.map_comap_of_surjective E.inv.hom hSurj (D.sections V.val)).symm
  have h₂ : ((D.sections V.val).comap E.inv.hom).map E.inv.hom = (P.map C).map E.inv.hom :=
    congrArg (fun Q : Ideal Γ(X, (⊤ : X.Opens)) => Q.map E.inv.hom) h
  have h₃ : (P.map C).map E.inv.hom = P.map (E.inv.hom.comp C) := Ideal.map_map C E.inv.hom
  exact h₁.trans (h₂.trans h₃)

/-- The same section ideal is principal on the actual image open and
its displayed generator is regular. -/
theorem nativeExceptionalPower_actualOpen_regularPrincipal [IsDomain A] (n : ℕ) :
    let c := (nativeExceptionalPowerActualChartReadback I t).inv
      ((algebraMap A (actualReesChart I t) t.val) ^ n)
    IsRegular c ∧
      (nativeExceptionalIdealSheaf I ^ n).sections (nativeExceptionalPowerActualChartOpen I t) =
        Ideal.span (Set.singleton c) := by
  let B := actualReesChart I t
  let E := nativeExceptionalPowerActualChartReadback I t
  let S := Localization.Away t.val
  let _ : IsDomain S := IsLocalization.Away.isDomain S t.property.2
  let H := I.affineBlowup t.val S
  let F : B →ₐ[A] S := H.val.comp (reesActualChartToAffineBlowup I t).toAlgHom
  have hF : Function.Injective F :=
    Subtype.val_injective.comp (reesActualChartToAffineBlowup I t).injective
  let _ : IsDomain B := Function.Injective.isDomain F.toRingHom hF
  let _ : IsDomain Γ(Proj (reesAlgebra.grade I), nativeExceptionalPowerActualChartOpen I t) :=
    Function.Injective.isDomain E.hom.hom (ConcreteCategory.injective_of_mono_of_preservesPullback E.hom)
  let b : B := (algebraMap A B t.val) ^ n
  have hb : b ≠ 0 := pow_ne_zero n (actualReesChart_generator_ne_zero I t)
  have hc : E.inv b ≠ 0 := fun z =>
    hb (ConcreteCategory.injective_of_mono_of_preservesPullback E.inv
      (z.trans (map_zero E.inv.hom).symm))
  refine ⟨IsRegular.of_ne_zero hc, (nativeExceptionalPower_actualOpen_sections I t n).trans ?_⟩
  have hp : nativeChartPowerIdeal I t n = Ideal.span (Set.singleton b) :=
    actualReesChart_power_principal I t n
  calc
    _ = (Ideal.span (Set.singleton b)).map E.inv.hom :=
      congrArg (fun Q : Ideal B => Q.map E.inv.hom) hp
    _ = _ := (Ideal.map_span E.inv.hom (Set.singleton b)).trans
      (congrArg Ideal.span (Set.image_singleton : E.inv.hom '' Set.singleton b = Set.singleton (E.inv b)))

end EPIPaperI.CobleSecondBlowupChart
