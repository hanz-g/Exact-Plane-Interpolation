import EPIPaperISexticOriginalADenseOpenAffine
import EPIPaperISexticOriginalSourceGenericPoint
import Mathlib.AlgebraicGeometry.Birational.Birational

/-! Paper I §13.6: the actual original finite parametrization into the
original quotient is birational over that quotient. The witness is the
same localized A source chart and its true two dominant open immersions. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]
variable (d : AffineImageRing K)

def literalOriginalADenseOpenToSource :
    literalOriginalADenseOpenScheme K d ⟶ Proj (grade K) :=
  literalOriginalADenseSourceChart K d ≫ literalSourceChartInclusion K 0

def literalOriginalADenseOpenToQuotient :
    literalOriginalADenseOpenScheme K d ⟶ LiteralSexticQuotientProj K :=
  literalOriginalADenseImageChart K d ≫ originalY0SpecInclusion K

theorem literalOriginalADenseOpen_over :
    literalOriginalADenseOpenToSource K d ≫ literalSexticOriginalToQuotient K =
      literalOriginalADenseOpenToQuotient K d := by
  let W := literalOriginalADenseOpenScheme K d
  let P := Proj (grade K)
  let Q := LiteralSexticQuotientProj K
  let A := Spec (CommRingCat.of (AffineImageRing K))
  let B := Spec (CommRingCat.of (SrcA K))
  let l : W ⟶ B := literalOriginalADenseSourceChart K d
  let r : W ⟶ A := literalOriginalADenseImageChart K d
  let s : B ⟶ P := literalSourceChartInclusion K 0
  let j : A ⟶ Q := originalY0SpecInclusion K
  let F : P ⟶ Q := literalSexticOriginalToQuotient K
  let f : B ⟶ A := Spec.map (CommRingCat.ofHom (actualImageFactorRing K))
  have hchart : s ≫ F = f ≫ j :=
    (literalSexticOriginalToQuotient_chart K 0).trans (literalOriginalQ_A_chartArrow K)
  have hlocal : l ≫ f = r := literalOriginalADenseAffine_square K d
  change (l ≫ s) ≫ F = r ≫ j
  exact (Category.assoc l s F).trans
    ((congrArg (fun k : B ⟶ Q => l ≫ k) hchart).trans
      ((Category.assoc l f j).symm.trans (congrArg (fun k : W ⟶ A => k ≫ j) hlocal)))

theorem literalOriginalADenseOpenToSource_isOpenImmersion :
    IsOpenImmersion (literalOriginalADenseOpenToSource K d) := by
  let l := literalOriginalADenseSourceChart K d
  let s := literalSourceChartInclusion K 0
  have hl : IsOpenImmersion l := literalOriginalADenseSourceChart_isOpenImmersion K d
  have hs : IsOpenImmersion s := literalSourceChartInclusion_isOpenImmersion K 0
  change IsOpenImmersion (l ≫ s)
  exact @IsOpenImmersion.comp _ _ _ l s hl hs

theorem literalOriginalADenseOpenToQuotient_isOpenImmersion
    (hd : Function.Bijective (Localization.awayMap (actualImageFactorRing K) d)) :
    IsOpenImmersion (literalOriginalADenseOpenToQuotient K d) := by
  let r := literalOriginalADenseImageChart K d
  let j := originalY0SpecInclusion K
  let _ : IsOpenImmersion r := literalOriginalADenseImageChart_isOpenImmersion K d hd
  let _ : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (originalY0SpecInclusion K))
  change IsOpenImmersion (r ≫ j)
  infer_instance

theorem literalOriginalADenseOpen_hitsGenerics (hd : actualImageFactorRing K d ≠ 0) :
    ∃ x : literalOriginalADenseOpenScheme K d,
      literalOriginalADenseOpenToSource K d x = genericPoint (Proj (grade K)) ∧
        literalOriginalADenseOpenToQuotient K d x = genericPoint (LiteralSexticQuotientProj K) := by
  let W := literalOriginalADenseOpenScheme K d
  let B := Spec (CommRingCat.of (SrcA K))
  let Q := LiteralSexticQuotientProj K
  let l : W ⟶ B := literalOriginalADenseSourceChart K d
  let _ : IsOpenImmersion l := literalOriginalADenseSourceChart_isOpenImmersion K d
  let s := literalSourceChartInclusion K 0
  let F := literalSexticOriginalToQuotient K
  let q : B ⟶ Q := literalSexticSourceChartToQuotientProj K 0
  let p : PrimeSpectrum (SrcA K) := literalOriginalSourceAZero K
  have hRange : l.opensRange = PrimeSpectrum.basicOpen (actualImageFactorRing K d) :=
    literalOriginalADenseSourceChart_opensRange K d
  have hp0 : p.asIdeal = (⊥ : Ideal (SrcA K)) := rfl
  have hbasic : p ∈ PrimeSpectrum.basicOpen (actualImageFactorRing K d) := by
    rw [PrimeSpectrum.mem_basicOpen, hp0]
    exact fun h => hd (Ideal.mem_bot.mp h)
  have hp : p ∈ l.opensRange := by
    rw [hRange]
    exact hbasic
  change p ∈ Set.range l at hp
  obtain ⟨x, hx⟩ := hp
  have hs : (l ≫ s) x = genericPoint (Proj (grade K)) :=
    (Scheme.Hom.comp_apply l s x).trans
      ((congrArg (fun z : B => s z) hx).trans (literalOriginalAZero_eq_sourceGeneric K))
  have hq : (l ≫ q) x = genericPoint Q :=
    (Scheme.Hom.comp_apply l q x).trans
      ((congrArg (fun z : B => q z) hx).trans (literalOriginalQ_A_chart_sendsZeroToGeneric K))
  have hproj : (l ≫ s) ≫ F = l ≫ q :=
    (Category.assoc l s F).trans
      (congrArg (fun g : B ⟶ Q => l ≫ g) (literalSexticOriginalToQuotient_chart K 0))
  have ht : literalOriginalADenseOpenToQuotient K d = l ≫ q :=
    (literalOriginalADenseOpen_over K d).symm.trans hproj
  exact ⟨x, hs, (congrArg (fun g : W ⟶ Q => g x) ht).trans hq⟩

private theorem isDominant_of_one_generic {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) (p : Y) (hx : f x = p) (hp : IsGenericPoint p (Set.univ : Set Y)) :
    IsDominant f := by
  constructor
  rw [DenseRange, dense_iff_closure_eq]
  have hsmall : ({p} : Set Y) ⊆ Set.range f := Set.singleton_subset_iff.mpr ⟨x, hx⟩
  have hm := closure_mono hsmall
  rw [isGenericPoint_def.mp hp] at hm
  exact Set.Subset.antisymm (Set.subset_univ _) hm

theorem literalOriginalADenseOpenToSource_isDominant (hd : actualImageFactorRing K d ≠ 0) :
    IsDominant (literalOriginalADenseOpenToSource K d) := by
  obtain ⟨x, hx, _⟩ := literalOriginalADenseOpen_hitsGenerics K d hd
  exact isDominant_of_one_generic _ x _ hx (genericPoint_spec (Proj (grade K)))

theorem literalOriginalADenseOpenToQuotient_isDominant (hd : actualImageFactorRing K d ≠ 0) :
    IsDominant (literalOriginalADenseOpenToQuotient K d) := by
  obtain ⟨x, _, hx⟩ := literalOriginalADenseOpen_hitsGenerics K d hd
  exact isDominant_of_one_generic _ x _ hx (genericPoint_spec (LiteralSexticQuotientProj K))

theorem literalSexticOriginalToQuotient_birationalOver [CharZero K] :
    Scheme.BirationalOver (literalSexticOriginalToQuotient K)
      (𝟙 (LiteralSexticQuotientProj K)) := by
  obtain ⟨d, _, hd, hb⟩ := literalOriginalAActualFactor_awayMap_bijective K
  let s := literalOriginalADenseOpenToSource K d
  let t := literalOriginalADenseOpenToQuotient K d
  let F := literalSexticOriginalToQuotient K
  let i : LiteralSexticQuotientProj K ⟶ LiteralSexticQuotientProj K := 𝟙 _
  let _ : IsOpenImmersion s := literalOriginalADenseOpenToSource_isOpenImmersion K d
  let _ : IsOpenImmersion t := literalOriginalADenseOpenToQuotient_isOpenImmersion K d hb
  let _ : IsDominant s := literalOriginalADenseOpenToSource_isDominant K d hd
  let _ : IsDominant t := literalOriginalADenseOpenToQuotient_isDominant K d hd
  have hs : Scheme.BirationalOver t F :=
    Scheme.Hom.birationalOver s F t (literalOriginalADenseOpen_over K d)
  have ht : Scheme.BirationalOver t i := Scheme.Hom.birationalOver t i t (Category.comp_id t)
  exact hs.symm.trans ht

end EPIPaperISexticProj
