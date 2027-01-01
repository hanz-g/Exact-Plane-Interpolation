import EPIPaperICobleSecondNativeExceptionalBinaryIso

/-! Keep the literal two affine arrows in the actual native fibre
isomorphism. The existing binary comparison proved only the structure
arrow in its public endpoint; this refinement exposes the chart maps
needed to glue the genuine moving Euler coordinate. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization BiranII
open scoped Polynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {A : Type u} [CommRing A] (I : Ideal A)

theorem nativeExceptionalFibre_iso_binaryProj_with_polynomial_arrows (t s : actualReesIndex I)
    (hCover : Set.range (nativeExceptionalFibreChart I t) ∪
      Set.range (nativeExceptionalFibreChart I s) = Set.univ)
    (e : nativeExceptionalChartRing I t ≃+* (A ⧸ I)[X])
    (f : nativeExceptionalChartRing I s ≃+* (A ⧸ I)[X])
    (he : ∀ c : A ⧸ I, e (nativeExceptionalChartBase I t c) = Polynomial.C c)
    (hf : ∀ c : A ⧸ I, f (nativeExceptionalChartBase I s c) = Polynomial.C c)
    (heX : e (nativeExceptionalChartQuotient I t (reesChartRatio I t s)) = Polynomial.X)
    (hfX : f (nativeExceptionalChartQuotient I s (reesChartRatio I s t)) = Polynomial.X) :
    ∃ F : NativeExceptionalFibre I ≅ standardBinaryProj (A ⧸ I),
      ∃ u₀ : standardBinaryChartRing (A ⧸ I) 0 ≃+* (A ⧸ I)[X],
      ∃ u₁ : standardBinaryChartRing (A ⧸ I) 1 ≃+* (A ⧸ I)[X],
      (∀ c : A ⧸ I, u₀ (algebraMap (A ⧸ I) (standardBinaryChartRing (A ⧸ I) 0) c) = Polynomial.C c) ∧
      (∀ c : A ⧸ I, u₁ (algebraMap (A ⧸ I) (standardBinaryChartRing (A ⧸ I) 1) c) = Polynomial.C c) ∧
      u₀ (TauCeti.MvPolynomial.awayXRatio (0 : Fin 2) (0 : Fin 2).rev) = Polynomial.X ∧
      u₁ (TauCeti.MvPolynomial.awayXRatio (1 : Fin 2) (1 : Fin 2).rev) = Polynomial.X ∧
      nativeExceptionalFibreChart I t ≫ F.hom =
        (exceptionalBinaryChartIso e u₀).hom ≫ standardBinaryChartArrow (A ⧸ I) 0 ∧
      nativeExceptionalFibreChart I s ≫ F.hom =
        (exceptionalBinaryChartIso f u₁).hom ≫ standardBinaryChartArrow (A ⧸ I) 1 ∧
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
  refine ⟨F,u₀,u₁,h₀,h₁,k₀,k₁,hFa,hFb,binaryCoverHomExt a b hCover _ _ ?_ ?_⟩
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
