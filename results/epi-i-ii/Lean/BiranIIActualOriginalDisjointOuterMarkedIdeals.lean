import BiranIIActualNativeSuppliedDisjointMarkedBatchReindex
import BiranIIOriginalMovingDirectionProjectivePlaneFirstChart
import EPIPaperIOriginalLabelledPointDisjointness
import EPIPaperICriticalOriginalProjectivePlaneProper

/-! Same original marked plane surface comparison for Corollary
4.7, before all Picard and cohomology elaboration. The supplied
attaching marks are fixed. The original physical chart is used
to establish distinctness and the native reindex theorem is then
applied directly. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.OriginalLabelledPointDisjointness
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v w
attribute [local instance 2100] Field.toCommRing
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_disjoint_outer_marked_ideals
    {k : Type u} [Field k]
    {A : Type v} [Fintype A] {B : Type w} [Fintype B] {s : ℕ}
    (p : A ⊕ B → k × k) (hp : Function.Injective p) (σ : A ⊕ B ≃ Fin s) :
    let p₀ : A → k × k := fun i => p (.inl i)
    let pF : Fin s → k × k := p ∘ σ.symm
    let I := originalFiniteProjectiveCenter p₀
    let P := originalFiniteProjectiveCenter pF
    ∀ (q : B → (Spec (.of k) ⟶ I.blowup))
      (_hq : ∀ j, q j ≫ I.blowupToBase = originalPointX₀ (p (.inr j)).1 (p (.inr j)).2),
      let L : I.blowup.IdealSheafData := ⨅ j, (q j).ker
      ∃ e : L.blowup ≅ P.blowup,
        e.hom ≫ P.blowupToBase = L.blowupToBase ≫ I.blowupToBase ∧
        (∀ i : A, ((originalPointX₀ (pF (σ (.inl i))).1 (pF (σ (.inl i))).2).ker.comap
          P.blowupToBase).comap e.hom =
          ((originalPointX₀ (p₀ i).1 (p₀ i).2).ker.comap I.blowupToBase).comap L.blowupToBase) ∧
        ∀ j : B, ((originalPointX₀ (pF (σ (.inr j))).1 (pF (σ (.inr j))).2).ker.comap
          P.blowupToBase).comap e.hom = (q j).ker.comap L.blowupToBase := by
  classical
  intro p₀ pF I P q hq L
  let π : originalPlane k ⟶ Spec (.of k) := Proj.toSpecCoeff (grade k)
  let _ : IsProper π := original_projective_plane_to_coefficient_isProper k
  let _ : IsSeparated π := inferInstance
  let _ : IsLocallyNoetherian (originalPlane k) := LocallyOfFiniteType.isLocallyNoetherian π
  let m (i : A ⊕ B) : Spec (.of k) ⟶ originalPlane k :=
    originalPointX₀ (p i).1 (p i).2
  have hbase (i : A ⊕ B) : m i ≫ π = 𝟙 (Spec (.of k)) :=
    originalPointX₀_over_coefficients (p i).1 (p i).2
  have hDistinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)) := by
    intro i j h
    exact hp (original_point_eq_forces_coordinates (p i).1 (p i).2 (p j).1 (p j).2
      (⊥ : PrimeSpectrum k) (⊥ : PrimeSpectrum k) h)
  exact actual_native_supplied_disjoint_marked_batch_reindex π m hbase hDistinct σ q hq

end
end BiranII.JointOrdinary
