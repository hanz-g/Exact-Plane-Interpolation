import EPIPaperISexticOriginalQPairSchemeCompatibility
import EPIPaperISexticOriginalY0NamedChartScheme
import Mathlib.AlgebraicGeometry.Gluing

/-! Glue the same original sextic chart arrows to the same quotient Proj,
and read their composite in the original plane charts. No target-preimage
criterion, image identification, finiteness, or nodality is assumed. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

private abbrev originalSourceOpenCover := (sexticAffineCover K).openCover

private def originalSourceChartToQ (i : (originalSourceOpenCover K).I₀) :
    (originalSourceOpenCover K).X i ⟶ LiteralSexticQuotientProj K :=
  literalSexticSourceChartToQuotientProj K i

private theorem originalSourceChartToQ_compatible (i j : (originalSourceOpenCover K).I₀) :
    pullback.fst ((originalSourceOpenCover K).f i) ((originalSourceOpenCover K).f j) ≫
      originalSourceChartToQ K i =
    pullback.snd ((originalSourceOpenCover K).f i) ((originalSourceOpenCover K).f j) ≫
      originalSourceChartToQ K j :=
  literalSexticSourceChartsToQuotient_compatible K i j

def literalSexticOriginalToQuotient : Proj (grade K) ⟶ LiteralSexticQuotientProj K :=
  (originalSourceOpenCover K).glueMorphisms (originalSourceChartToQ K)
    (originalSourceChartToQ_compatible K)

theorem literalSexticOriginalToQuotient_chart (i : Fin 3) :
    literalSourceChartInclusion K i ≫ literalSexticOriginalToQuotient K =
      literalSexticSourceChartToQuotientProj K i :=
  (originalSourceOpenCover K).ι_glueMorphisms (originalSourceChartToQ K)
    (originalSourceChartToQ_compatible K) i

abbrev literalSexticOriginalPlaneInclusion (i : Fin 3) :
    Spec (CommRingCat.of (PlaneChart K i)) ⟶ Proj (planeGrade K) :=
  Proj.awayι (planeGrade K) (planeY K i) (planeY_grade K i) Nat.zero_lt_one

theorem literalQStandardInclusion_over_originalPlane (i : Fin 3) :
    literalQStandardInclusion K i ≫ literalSexticOriginalQuotientToPlane K =
      Spec.map (CommRingCat.ofHom (literalSexticGradedChartQuotient K i)) ≫
        literalSexticOriginalPlaneInclusion K i :=
  Proj.awayι_comp_map (literalSexticGradedQuotientHom K)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective (literalSexticGradedQuotientHom K)
      (literalSexticGradedQuotientHom_surjective K))
    Nat.zero_lt_one (planeY K i) (planeY_grade K i)

def literalSexticOriginalToPlane : Proj (grade K) ⟶ Proj (planeGrade K) :=
  literalSexticOriginalToQuotient K ≫ literalSexticOriginalQuotientToPlane K

theorem literalSexticOriginalToPlane_chart (i : Fin 3) :
    literalSourceChartInclusion K i ≫ literalSexticOriginalToPlane K =
      Spec.map (CommRingCat.ofHom (literalPullback K i)) ≫
        literalSexticOriginalPlaneInclusion K i := by
  let s := literalSourceChartInclusion K i
  let F := literalSexticOriginalToQuotient K
  let j := literalSexticOriginalQuotientToPlane K
  let g := Spec.map (CommRingCat.ofHom (literalSexticQuotientChartPullback K i))
  let q := Spec.map (CommRingCat.ofHom (literalSexticGradedChartQuotient K i))
  let k := literalQStandardInclusion K i
  let v := literalSexticOriginalPlaneInclusion K i
  change s ≫ (F ≫ j) = _
  calc
    _ = (s ≫ F) ≫ j := (Category.assoc s F j).symm
    _ = (g ≫ k) ≫ j :=
      congrArg (fun a => a ≫ j) (literalSexticOriginalToQuotient_chart K i)
    _ = g ≫ (k ≫ j) := Category.assoc g k j
    _ = g ≫ (q ≫ v) := congrArg (fun a => g ≫ a) (literalQStandardInclusion_over_originalPlane K i)
    _ = (g ≫ q) ≫ v := (Category.assoc g q v).symm
    _ = _ := congrArg (fun a => a ≫ v) (literalSexticQuotientChartPullback_Spec K i)

end EPIPaperISexticProj
