import EPIPaperISexticOriginalCobleOldSeparatorPlaneProjection
import EPIPaperISexticOriginalCobleCubicSquareActualPlaneSection
import EPIPaperISexticOriginalCobleCubicOldPlaneFrameRead
import EPIPaperISexticOriginalCobleOldExceptionalFibreActualLeft

/-! The same cubic's actual Y₀-framed section does not vanish on the
whole original omitted E_i. Direct evaluation on the true marked
Spec K proves this without constructing a new polynomial cover. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.SectionReadback
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark (pointEval)
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev P := originalPlane K
private abbrev O := originalCobleCubicSquarePlaneOpen K 0
private abbrev π := originalCobleGluedOldProjection K
private abbrev μ (i : Fin 10) := originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i)

theorem original_coble_chosen_cubic_plane_unit_at_omitted_field_point
    (i : Fin 10) (p : planeGrade K 3)
    (hp : originalCobleCubicAtNode K (originalCobleFinTenOrder i) p.val ≠ 0)
    (y : Spec (CommRingCat.of K)) :
    μ K i y ∈ (P K).basicOpen (originalCoblePlaneHomogeneousChartCoefficient K 3 p 0) := by
  let F := originalCobleCubicOnOldAffinePlane K p
  let f := parameterization K
  let u := originalCoblePlaneHomogeneousChartCoefficient K 3 p 0
  let m := originalCobleOldMarkedAffineFieldPoint K i
  let c := (pointEval (originalCobleOldRosterA K i) (originalCobleOldRosterB K i)).toRingHom
  let σ := Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))
  have hF : ((f.appLE (O K) ⊤ (top_le_preimage_originalOpen K)).hom u) = σ.inv.hom F :=
    parameterization_appLE_awayToSection K (originalCobleCubicPlaneNumerator K p)
  have hOpen : f ⁻¹ᵁ (P K).basicOpen u = PrimeSpectrum.basicOpen F :=
    ((Scheme.basicOpen_appLE f (⊤ : (affinePlane K).Opens) (O K)
      (top_le_preimage_originalOpen K) u).trans (top_inf_eq _)).symm.trans
      ((congrArg (affinePlane K).basicOpen hF).trans (basicOpen_eq_of_affine (R := CommRingCat.of (Poly₂ K)) F))
  have he : c F = originalCobleCubicAtNode K (originalCobleFinTenOrder i) p.val :=
    originalCobleCubicOldPlaneEvaluationAtSameMark K p (originalCobleFinTenOrder i)
  have hy : m y ∈ PrimeSpectrum.basicOpen F := by
    let y₀ : PrimeSpectrum K := y
    change c F ∉ y₀.asIdeal
    intro h
    exact y₀.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem y₀.asIdeal h
      (isUnit_iff_ne_zero.mpr (he.symm ▸ hp)))
  have hf : f (m y) ∈ (P K).basicOpen u := hOpen.ge hy
  have hm := congrArg (fun q : Spec (CommRingCat.of K) ⟶ P K => q y)
    (originalCobleOldMarkedAffineFieldPoint_over_plane K i)
  exact hm ▸ hf

theorem original_coble_chosen_cubic_unit_neighbourhood_contains_whole_actual_Ei
    (i : Fin 10) (p : planeGrade K 3)
    (hp : originalCobleCubicAtNode K (originalCobleFinTenOrder i) p.val ≠ 0)
    (x : OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)) :
    pullback.fst (π K) (μ K i) x ∈
      (OriginalCobleGluedOldArm K).basicOpen
        ((π K).app (O K) (originalCoblePlaneHomogeneousChartCoefficient K 3 p 0)) := by
  let b := originalCoblePlaneHomogeneousChartCoefficient K 3 p 0
  let l := pullback.fst (π K) (μ K i)
  let r := pullback.snd (π K) (μ K i)
  have hBase : (π K) (l x) = μ K i (r x) :=
    congrArg (fun q : OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i) ⟶
      P K => q x) pullback.condition
  have hpt : (π K) (l x) ∈ (P K).basicOpen b := hBase.symm ▸
    original_coble_chosen_cubic_plane_unit_at_omitted_field_point K i p hp (r x)
  exact (Scheme.preimage_basicOpen (π K) b).le hpt

end EPIPaperISexticProj.E0AlgebraicSpecialization
