import EPIPaperICobleSecondNativeExceptionalBinaryOverlap
import EPIPaperICobleStandardBinaryProjCoefficient
import EPIPaperICobleTwoOpenIso

/-! Gluing the genuine two charts of one exceptional fibre to its standard
binary polynomial Proj. This remains on one affine open of the original
second centre and gives the actual projection to that affine centre. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization BiranII
open scoped Polynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem standardBinaryChartRanges_cover (D : Type u) [CommRing D] :
    Set.range (standardBinaryChartArrow D 0) ∪ Set.range (standardBinaryChartArrow D 1) =
      (Set.univ : Set ↥(standardBinaryProj D)) := by
  let C := (standardBinaryCover D).openCover
  apply Set.eq_univ_iff_forall.mpr
  intro x
  obtain ⟨i,y,hy⟩ := C.exists_eq x
  change Fin 2 at i
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with h | h
  · subst i
    change standardBinaryChartArrow D 0 y = x at hy
    exact Or.inl ⟨y,hy⟩
  · subst i
    change standardBinaryChartArrow D 1 y = x at hy
    exact Or.inr ⟨y,hy⟩

variable {A : Type u} [CommRing A] (I : Ideal A)

theorem nativeExceptionalBinaryChartIso_over (t : actualReesIndex I) (i : Fin 2)
    (e : nativeExceptionalChartRing I t ≃+* (A ⧸ I)[X])
    (f : standardBinaryChartRing (A ⧸ I) i ≃+* (A ⧸ I)[X])
    (he : ∀ c : A ⧸ I, e (nativeExceptionalChartBase I t c) = Polynomial.C c)
    (hf : ∀ c : A ⧸ I, f (algebraMap (A ⧸ I) (standardBinaryChartRing (A ⧸ I) i) c) =
      Polynomial.C c) :
    (exceptionalBinaryChartIso e f).hom ≫ standardBinaryChartArrow (A ⧸ I) i ≫
      standardBinaryProjection (A ⧸ I) =
      Spec.map (CommRingCat.ofHom (nativeExceptionalChartBase I t)) := by
  let D := A ⧸ I
  let P := D[X]
  let B := nativeExceptionalChartRing I t
  let C := standardBinaryChartRing D i
  let a : CommRingCat.of D ⟶ CommRingCat.of B := CommRingCat.ofHom (nativeExceptionalChartBase I t)
  let b : CommRingCat.of D ⟶ CommRingCat.of C := CommRingCat.ofHom (algebraMap D C)
  let c : CommRingCat.of D ⟶ CommRingCat.of P := CommRingCat.ofHom Polynomial.C
  let e' : CommRingCat.of B ⟶ CommRingCat.of P := CommRingCat.ofHom e.toRingHom
  let f' : CommRingCat.of C ⟶ CommRingCat.of P := CommRingCat.ofHom f.toRingHom
  let E : Spec (CommRingCat.of P) ≅ Spec (CommRingCat.of B) :=
    Scheme.Spec.mapIso e.toCommRingCatIso.op
  let F : Spec (CommRingCat.of P) ≅ Spec (CommRingCat.of C) :=
    Scheme.Spec.mapIso f.toCommRingCatIso.op
  have ha : a ≫ e' = c := CommRingCat.hom_ext (RingHom.ext he)
  have hb : b ≫ f' = c := CommRingCat.hom_ext (RingHom.ext hf)
  have ha' : E.hom ≫ Spec.map a = Spec.map c :=
    (Spec.map_comp a e').symm.trans (congrArg (fun z : CommRingCat.of D ⟶ CommRingCat.of P =>
      Spec.map z) ha)
  have hb' : F.hom ≫ Spec.map b = Spec.map c :=
    (Spec.map_comp b f').symm.trans (congrArg (fun z : CommRingCat.of D ⟶ CommRingCat.of P =>
      Spec.map z) hb)
  apply (cancel_epi E.hom).mp
  calc
    _ = F.hom ≫ standardBinaryChartArrow D i ≫ standardBinaryProjection D := by
      change E.hom ≫ (E.inv ≫ F.hom) ≫ standardBinaryChartArrow D i ≫ standardBinaryProjection D = _
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = F.hom ≫ Spec.map b := congrArg (fun z => F.hom ≫ z) (standardBinaryChartArrow_over D i)
    _ = Spec.map c := hb'
    _ = _ := ha'.symm

theorem nativeExceptionalFibre_iso_binaryProj_overCentre (t s : actualReesIndex I)
    (hCover : Set.range (nativeExceptionalFibreChart I t) ∪
      Set.range (nativeExceptionalFibreChart I s) = Set.univ)
    (e : nativeExceptionalChartRing I t ≃+* (A ⧸ I)[X])
    (f : nativeExceptionalChartRing I s ≃+* (A ⧸ I)[X])
    (he : ∀ c : A ⧸ I, e (nativeExceptionalChartBase I t c) = Polynomial.C c)
    (hf : ∀ c : A ⧸ I, f (nativeExceptionalChartBase I s c) = Polynomial.C c)
    (heX : e (nativeExceptionalChartQuotient I t (reesChartRatio I t s)) = Polynomial.X)
    (hfX : f (nativeExceptionalChartQuotient I s (reesChartRatio I s t)) = Polynomial.X) :
    ∃ F : NativeExceptionalFibre I ≅ standardBinaryProj (A ⧸ I),
      F.hom ≫ standardBinaryProjection (A ⧸ I) = nativeExceptionalFibreToCentre I := by
  let D := A ⧸ I
  obtain ⟨u₀,h₀,k₀⟩ := standardBinaryChart_polynomial D (0 : Fin 2)
  obtain ⟨u₁,h₁,k₁⟩ := standardBinaryChart_polynomial D (1 : Fin 2)
  obtain ⟨k,hk₀,hk₁⟩ :=
    nativeExceptionalBinary_mixedOverlap I t s e f he hf heX hfX u₀ u₁ h₀ h₁ k₀ k₁
  let a := nativeExceptionalFibreChart I t
  let b := nativeExceptionalFibreChart I s
  let c := standardBinaryChartArrow D 0
  let d := standardBinaryChartArrow D 1
  let : IsOpenImmersion a := nativeExceptionalFibreChart_openImmersion I t
  let : IsOpenImmersion b := nativeExceptionalFibreChart_openImmersion I s
  let : IsOpenImmersion c := by
    change IsOpenImmersion (standardBinaryChartArrow D 0)
    infer_instance
  let : IsOpenImmersion d := by
    change IsOpenImmersion (standardBinaryChartArrow D 1)
    infer_instance
  obtain ⟨F,hFa,hFb⟩ := iso_of_binaryOpenCovers a b c d hCover (standardBinaryChartRanges_cover D)
    (exceptionalBinaryChartIso e u₀) (exceptionalBinaryChartIso f u₁) k hk₀ hk₁
  refine ⟨F, binaryCoverHomExt a b hCover _ _ ?_ ?_⟩
  · calc
      _ = (a ≫ F.hom) ≫ standardBinaryProjection D := (Category.assoc _ _ _).symm
      _ = ((exceptionalBinaryChartIso e u₀).hom ≫ c) ≫ standardBinaryProjection D :=
        congrArg (fun z => z ≫ standardBinaryProjection D) hFa
      _ = (exceptionalBinaryChartIso e u₀).hom ≫ c ≫ standardBinaryProjection D :=
        Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom (nativeExceptionalChartBase I t)) :=
        nativeExceptionalBinaryChartIso_over I t 0 e u₀ he h₀
      _ = a ≫ nativeExceptionalFibreToCentre I := (nativeExceptionalFibreChart_centre I t).symm
  · calc
      _ = (b ≫ F.hom) ≫ standardBinaryProjection D := (Category.assoc _ _ _).symm
      _ = ((exceptionalBinaryChartIso f u₁).hom ≫ d) ≫ standardBinaryProjection D :=
        congrArg (fun z => z ≫ standardBinaryProjection D) hFb
      _ = (exceptionalBinaryChartIso f u₁).hom ≫ d ≫ standardBinaryProjection D :=
        Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom (nativeExceptionalChartBase I s)) :=
        nativeExceptionalBinaryChartIso_over I s 1 f u₁ hf h₁
      _ = b ≫ nativeExceptionalFibreToCentre I := (nativeExceptionalFibreChart_centre I s).symm

end EPIPaperI.CobleSecondBlowupChart
