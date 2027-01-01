import EPIPaperISexticOriginalBCQuotientChartFactor
import EPIPaperISexticOriginalQuotientFunctionField

/-! Compare the map on the A chart with the affine image map over the Q₀ open. The zero prime
maps to the generic point of Q. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

theorem literalOriginalQ_A_chartPullback :
    literalSexticQuotientChartPullback K 0 =
      (actualImageFactorRing K).comp (literalY0AffineImageToNamedChart K).symm.toRingHom := by
  apply RingHom.ext
  intro a
  obtain ⟨p, rfl⟩ := literalSexticGradedChartQuotient_surjective K 0 a
  have h₁ : (literalSexticQuotientChartPullback K 0
      (literalSexticGradedChartQuotient K 0 p) : SrcA K) = literalPullback K 0 p :=
    RingHom.congr_fun (literalSexticQuotientChartPullback_comp K 0) p
  have h₂ : (literalPullback K 0 p : SrcA K) = chartPullback K p :=
    RingHom.congr_fun (literalPullback_A K) p
  have h₃ : chartPullback K p =
      actualImageFactorRing K ((literalY0AffineImageToNamedChart K).symm
        (literalSexticGradedChartQuotient K 0 p)) :=
    (RingHom.congr_fun (literalY0AffineImageToNamedChart_factor K) p).symm
  exact h₁.trans (h₂.trans h₃)

private theorem literalE3sY0Inclusion_chart :
    originalY0SpecInclusion K =
      Spec.map (CommRingCat.ofHom (literalY0AffineImageToNamedChart K).symm.toRingHom) ≫
        Proj.awayι (literalSexticQuotientPiece K)
          (literalSexticGradedQuotientHom K (planeY K 0))
          ((literalSexticGradedQuotientHom K).map_mem (planeY_grade K 0)) Nat.zero_lt_one := by
  let v := Spec.map (CommRingCat.ofHom (literalY0AffineImageToNamedChart K).symm.toRingHom)
  let o := (literalSexticQuotientY0Open K).ι
  let k := (literalSexticQuotientY0Native K).inv
  calc
    _ = (literalSexticQuotientY0ChartIso K).inv ≫ o := rfl
    _ = (v ≫ k) ≫ o :=
      congrArg (fun a => a ≫ o) (literalSexticQuotientY0ChartIso_inv K)
    _ = v ≫ (k ≫ o) := Category.assoc v k o
    _ = _ := rfl

theorem literalOriginalQ_A_chartArrow :
    literalSexticSourceChartToQuotientProj K 0 =
      Spec.map (CommRingCat.ofHom (actualImageFactorRing K)) ≫ originalY0SpecInclusion K := by
  let j := Proj.awayι (literalSexticQuotientPiece K)
    (literalSexticGradedQuotientHom K (planeY K 0))
    ((literalSexticGradedQuotientHom K).map_mem (planeY_grade K 0)) Nat.zero_lt_one
  let e := CommRingCat.ofHom (literalY0AffineImageToNamedChart K).symm.toRingHom
  let g := CommRingCat.ofHom (actualImageFactorRing K)
  let k : Spec (CommRingCat.of (SrcA K)) ⟶ LiteralSexticQuotientProj K :=
    literalSexticSourceChartToQuotientProj K 0
  let p : LiteralY0NamedChart K →+* SrcA K := literalSexticQuotientChartPullback K 0
  have h₀ : k = Spec.map (CommRingCat.ofHom p) ≫ j := rfl
  have h₁ : Spec.map (CommRingCat.ofHom p) ≫ j = Spec.map (e ≫ g) ≫ j :=
    congrArg (fun f : LiteralY0NamedChart K →+* SrcA K => Spec.map (CommRingCat.ofHom f) ≫ j)
      (literalOriginalQ_A_chartPullback K)
  have h₂ : Spec.map (e ≫ g) ≫ j = (Spec.map g ≫ Spec.map e) ≫ j :=
    congrArg (fun f => f ≫ j) (Spec.map_comp e g)
  have h₃ : (Spec.map g ≫ Spec.map e) ≫ j = Spec.map g ≫ (Spec.map e ≫ j) :=
    Category.assoc _ _ _
  have h₄ : Spec.map g ≫ (Spec.map e ≫ j) = Spec.map g ≫ originalY0SpecInclusion K :=
    congrArg (fun f => Spec.map g ≫ f) (literalE3sY0Inclusion_chart K).symm
  change k = Spec.map g ≫ originalY0SpecInclusion K
  exact h₀.trans (h₁.trans (h₂.trans (h₃.trans h₄)))

private theorem literalOriginalSourceA_isDomain : IsDomain (SrcA K) := by
  have hA : formA K ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero (R := K) (0 : Fin 2)))
      (pow_ne_zero _ (MvPolynomial.X_ne_zero (R := K) (1 : Fin 2)))
  let _ : IsDomain (Localization.Away (formA K)) := Localization.Away.isDomain hA
  exact Function.Injective.isDomain
    (algebraMap (SrcA K) (Localization.Away (formA K))) (HomogeneousLocalization.val_injective _)

def literalOriginalSourceAZero : Spec (CommRingCat.of (SrcA K)) := by
  let _ : IsDomain (SrcA K) := literalOriginalSourceA_isDomain K
  exact (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (SrcA K))

theorem literalOriginalQ_A_chart_sendsZeroToGeneric :
    literalSexticSourceChartToQuotientProj K 0 (literalOriginalSourceAZero K) =
      genericPoint (LiteralSexticQuotientProj K) := by
  have hs : (Spec.map (CommRingCat.ofHom (actualImageFactorRing K))) (literalOriginalSourceAZero K) =
      genericPoint (Spec (CommRingCat.of (AffineImageRing K))) := by
    rw [genericPoint_eq_bot_of_affine (CommRingCat.of (AffineImageRing K))]
    apply PrimeSpectrum.ext
    change Ideal.comap (actualImageFactorRing K) (⊥ : Ideal (SrcA K)) = ⊥
    exact (RingHom.ker_eq_comap_bot (actualImageFactorRing K)).symm.trans
      ((RingHom.injective_iff_ker_eq_bot (actualImageFactorRing K)).mp
        (actualImageFactorRing_injective K))
  let f : Spec (CommRingCat.of (SrcA K)) ⟶ Spec (CommRingCat.of (AffineImageRing K)) :=
    Spec.map (CommRingCat.ofHom (actualImageFactorRing K))
  let j := originalY0SpecInclusion K
  let p : Spec (CommRingCat.of (SrcA K)) := literalOriginalSourceAZero K
  let k : Spec (CommRingCat.of (SrcA K)) ⟶ LiteralSexticQuotientProj K :=
    literalSexticSourceChartToQuotientProj K 0
  have hk : k = f ≫ j := literalOriginalQ_A_chartArrow K
  have h₁ : k p = (f ≫ j) p :=
    congrArg (fun g : Spec (CommRingCat.of (SrcA K)) ⟶ LiteralSexticQuotientProj K => g p) hk
  have h₂ : (f ≫ j) p = j (f p) := Scheme.Hom.comp_apply f j p
  have h₃ : j (f p) = j (genericPoint (Spec (CommRingCat.of (AffineImageRing K)))) :=
    congrArg (fun y : Spec (CommRingCat.of (AffineImageRing K)) => j y) hs
  change k p = _
  exact h₁.trans (h₂.trans (h₃.trans (originalY0GenericPoint_image K)))

end EPIPaperISexticProj
