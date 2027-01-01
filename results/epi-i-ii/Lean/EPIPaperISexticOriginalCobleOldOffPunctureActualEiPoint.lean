import EPIPaperISexticOriginalCobleOldLeftMarkDispatch
import EPIPaperISexticOriginalCobleOldExceptionalFibreActualLeft

/-! Every actual old point outside the true puncture lies on one
whole original exceptional fibre, with the exact ten-mark label. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open A743 TwoOpenBase TwoOpenRees TwoOpenRelativeGlue
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev μ (i : Fin 10) := originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i)

theorem original_coble_old_off_puncture_point_lies_on_labelled_actual_Ei
    (x : Y K) (hx : x ∉ originalCobleOldDensePuncture K) :
    ∃ (i : Fin 10) (y : OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)),
      pullback.fst (π K) (μ K i) y = x := by
  classical
  have hxBase : π K x ∉ originalCobleMarkedPlaneComplement K := hx
  have hsupp : π K x ∈ (originalCobleOldCenterIdeal K).support := by
    apply Classical.not_not.mp
    intro h
    apply hxBase
    exact (congrArg (fun U => π K x ∈ U) (originalCobleOldCenter_complement_eq K)).mp h
  have hS :
      ((originalCobleOldCenterIdeal K).support : Set (originalPlane K)) =
        {z | ∃ i : Fin 10, (1 : ℕ) ≠ 0 ∧
          z ∈ Set.range (originalPointX₀ (originalCobleOldRosterA K i) (originalCobleOldRosterB K i))} := by
    simpa only [pow_one,originalCobleOldCenterIdeal] using
      EPIPaperI.OriginalX0WeightedSupport.original_weightedIntersection_support_exact
        (originalCobleOldRosterA K) (originalCobleOldRosterB K) (fun _ : Fin 10 => (1 : ℕ))
  have hs : π K x ∈ ((originalCobleOldCenterIdeal K).support : Set (originalPlane K)) := hsupp
  rw [hS] at hs
  obtain ⟨i,_,z,hz⟩ := hs
  have hf : originalPointX₀ (originalCobleOldRosterA K i) (originalCobleOldRosterB K i) = μ K i :=
    originalCobleOldMarkedAffineFieldPoint_over_plane K i
  have hxz : π K x = μ K i z :=
    hz.symm.trans (congrArg (fun t : Spec (CommRingCat.of K) ⟶ originalPlane K => t z) hf)
  obtain ⟨y,hy,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := π K) (g := μ K i) x z hxz
  exact ⟨i,y,hy⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
