import EPIPaperISexticAffineImageSpec

/-! The fraction map of the actual ring arrow on the original A chart
is bijective in characteristic zero. No canonical image Scheme, Scheme
functionField, independent abstract field equivalence, or normalization
is used in this affine proof. -/
noncomputable section

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

local instance originalAFractionSource_isDomain : IsDomain (SrcA K) :=
  Function.Injective.isDomain (literalRatPointSource K) (literalRatPointSource_injective K)

theorem actualImageFactorRing_ratRead (a : AffineImageRing K) :
    literalRatPointSource K (actualImageFactorRing K a) = affineImageInclusion K a := by
  have hs : Function.Surjective (Ideal.Quotient.mk (affineImageIdeal K)) :=
    Ideal.Quotient.mk_surjective
  obtain ⟨p, rfl⟩ := hs a
  have h₁ : actualImageFactorRing K (Ideal.Quotient.mk (affineImageIdeal K) p) =
      affinePlaneMap K p :=
    RingHom.congr_fun (actualImageFactorRing_comp K) p
  have h₂ : literalRatPointSource K (affinePlaneMap K p) = affineRatMap K p := rfl
  have h₃ : affineImageInclusion K (Ideal.Quotient.mk (affineImageIdeal K) p) =
      affineRatMap K p :=
    Ideal.kerLiftAlg_mk (affineRatMap K) p
  exact (congrArg (literalRatPointSource K) h₁).trans (h₂.trans h₃.symm)

private def actualAFracBase : AffineImageRing K →+* FractionRing (SrcA K) :=
  (algebraMap (SrcA K) (FractionRing (SrcA K))).comp (actualImageFactorRing K)

private theorem actualAFracBase_injective : Function.Injective (actualAFracBase K) :=
  (IsFractionRing.injective (SrcA K) (FractionRing (SrcA K))).comp (actualImageFactorRing_injective K)

def literalOriginalAActualFractionMap : AffineImageField K →+* FractionRing (SrcA K) :=
  IsFractionRing.lift (A := AffineImageRing K) (K := AffineImageField K)
    (g := actualAFracBase K) (actualAFracBase_injective K)

theorem literalOriginalAActualFractionMap_algebraMap (a : AffineImageRing K) :
    literalOriginalAActualFractionMap K (algebraMap (AffineImageRing K) (AffineImageField K) a) =
      algebraMap (SrcA K) (FractionRing (SrcA K)) (actualImageFactorRing K a) :=
  IsFractionRing.lift_algebraMap (A := AffineImageRing K) (K := AffineImageField K)
    (g := actualAFracBase K) (actualAFracBase_injective K) a

def literalOriginalASourceFractionRead : FractionRing (SrcA K) →+* RatFunc K :=
  IsFractionRing.lift (A := SrcA K) (K := FractionRing (SrcA K))
    (g := literalRatPointSource K) (literalRatPointSource_injective K)

theorem literalOriginalASourceFractionRead_algebraMap (a : SrcA K) :
    literalOriginalASourceFractionRead K (algebraMap (SrcA K) (FractionRing (SrcA K)) a) =
      literalRatPointSource K a :=
  IsFractionRing.lift_algebraMap (A := SrcA K) (K := FractionRing (SrcA K))
    (g := literalRatPointSource K) (literalRatPointSource_injective K) a

theorem literalOriginalAActualFractionMap_comp_read :
    (literalOriginalASourceFractionRead K).comp (literalOriginalAActualFractionMap K) =
      (affineImageFieldHom K).toRingHom := by
  apply IsFractionRing.ringHom_ext (A := AffineImageRing K)
  intro a
  change literalOriginalASourceFractionRead K
    (literalOriginalAActualFractionMap K (algebraMap (AffineImageRing K) (AffineImageField K) a)) =
      affineImageFieldHom K (algebraMap (AffineImageRing K) (AffineImageField K) a)
  rw [literalOriginalAActualFractionMap_algebraMap, literalOriginalASourceFractionRead_algebraMap,
    affineImageFieldHom_algebraMap]
  exact actualImageFactorRing_ratRead K a

theorem literalOriginalAActualFractionMap_bijective [CharZero K] :
    Function.Bijective (literalOriginalAActualFractionMap K) := by
  refine ⟨(literalOriginalAActualFractionMap K).injective, ?_⟩
  intro b
  obtain ⟨a, ha⟩ := affineImageFieldHom_surjective K (literalOriginalASourceFractionRead K b)
  refine ⟨a, (literalOriginalASourceFractionRead K).injective ?_⟩
  have h := RingHom.congr_fun (literalOriginalAActualFractionMap_comp_read K) a
  exact h.trans ha

end EPIPaperISexticProj
