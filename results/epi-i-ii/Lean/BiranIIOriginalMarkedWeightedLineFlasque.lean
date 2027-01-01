import BiranIINativeMarkedThickLineFlasque
import BiranIINativeWeightedTupleLineFlasque

/-! On the true original marked surface, every positive thick-mark
line is flasque. Hence for the literal product of the original
weighted ideal powers, the higher cohomology of the weighted BASE
line equals that of the base line through the actual inclusion. This
does not claim higher cohomology of the blown-up old surface. -/
namespace BiranII.OriginalMarkedWeightedHigherCohomology
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram
open BiranII.NativeMarkedThickLineFlasque BiranII.NativeWeightedTupleLineFlasque
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_original_marked_weighted_line_isFlasque
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k))
    {ι : Type v} [Fintype ι]
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (A : ι → Type u) [∀ i, CommRing (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
    (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
    (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
    (w : ι → ℕ) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    let K : Y.IdealSheafData := ∏ i ∈ (Finset.univ : Finset ι), (p i).ker ^ w i
    (nativePushPullLine K.subschemeι D₀).presheaf.IsFlasque := by
  classical
  intro K
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : ∀ i : ι, IsClosedImmersion (p i) := fun i =>
    isClosedImmersion_of_comp_eq_id π (p i) (hbase i)
  let _ : ∀ i : ι, QuasiCompact (p i) := fun i => by
    constructor
    intro V _ _
    exact (Set.toFinite ((p i) ⁻¹' V : Set (PrimeSpectrum k))).isCompact
  have hK (i : ι) : ((p i).ker.support : Set ↥Y) = Set.range (p i) := by
    rw [Scheme.Hom.support_ker,(p i).isClosedEmbedding.isClosed_range.closure_eq]
  have hDis : Pairwise (fun a b : ι =>
      Disjoint (((p a).ker).support : Set ↥Y) (((p b).ker).support : Set ↥Y)) := by
    intro a b hab
    rw [hK a,hK b]
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (avoid a b (Ne.symm hab)) (owns a hx) hy
  exact actual_native_weighted_tuple_line_isFlasque (Finset.univ : Finset ι)
    (fun i => (p i).ker) w K rfl hDis D₀ hD₀
    (fun a => actual_native_marked_thick_line_isFlasque (p a.val) (w a.val) D₀)

end
end BiranII.OriginalMarkedWeightedHigherCohomology
