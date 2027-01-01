import BiranIINativeOrderedSchemePower
import BiranIINativeOrderedDistinctConfiguration
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import EPINativeCountableOpenPoint

/-! Actual original ordered Cartesian configuration: geometric integrality
and one simultaneous rational marking for countably many nonempty opens.
No choice of another parameter space or reordering of the marks. -/
namespace EPI.NativeOrderedCountableConfiguration
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open EPI.NativeCountableOpenPoint
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_orderedGround_locallyOfFiniteType
    {X S : Scheme.{u}} (p : X ⟶ S) [LocallyOfFiniteType p] (n : ℕ) :
    LocallyOfFiniteType (orderedGround p n) := by
  induction n with
  | zero =>
    change LocallyOfFiniteType (𝟙 S)
    infer_instance
  | succ n ih =>
    let : LocallyOfFiniteType (orderedGround p n) := ih
    change LocallyOfFiniteType (pullback.fst p (orderedGround p n) ≫ p)
    infer_instance

theorem actual_orderedGround_geometricallyIntegral
    {X S : Scheme.{u}} (p : X ⟶ S) [GeometricallyIntegral p]
    [LocallyOfFiniteType p] (n : ℕ) :
    GeometricallyIntegral (orderedGround p n) := by
  induction n with
  | zero =>
    change GeometricallyIntegral (𝟙 S)
    exact TauCeti.AlgebraicGeometry.geometricallyIntegral_of_isIso _
  | succ n ih =>
    let : GeometricallyIntegral (orderedGround p n) := ih
    change GeometricallyIntegral (pullback.fst p (orderedGround p n) ≫ p)
    exact TauCeti.AlgebraicGeometry.GeometricallyIntegral.pullback_fst_comp p
      (orderedGround p n)

theorem actual_orderedPower_integral
    (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [GeometricallyIntegral p] [LocallyOfFiniteType p] (n : ℕ) :
    IsIntegral (orderedPower p n) := by
  let : GeometricallyIntegral (orderedGround p n) :=
    actual_orderedGround_geometricallyIntegral p n
  exact GeometricallyIntegral.isIntegral_of_subsingleton (orderedGround p n)

/-- All prescribed opens and the actual pairwise-distinct configuration
open contain the same rational point. The projections give the same
ordered marks for every open, not a separate choice for each system. -/
theorem actual_ordered_configuration_countable_simultaneous
    (k : Type u) [Field k] [IsAlgClosed k] [Uncountable k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [GeometricallyIntegral p] [LocallyOfFiniteType p] [IsSeparated p]
    (n : ℕ) (hDistinct : orderedDistinctOpen p n ≠ ⊥)
    (W : (orderedPower p n).Opens) (hW : W ≠ ⊥)
    {δ : Type v} [Countable δ] (O : δ → (orderedPower p n).Opens)
    (hO : ∀ d, O d ≠ ⊥) :
    ∃ q : Spec (.of k) ⟶ orderedPower p n,
      q ≫ orderedGround p n = 𝟙 _ ∧
      (∀ i : Fin n, (q ≫ orderedProjection p n i) ≫ p = 𝟙 _) ∧
      q (IsLocalRing.closedPoint k) ∈ orderedDistinctOpen p n ∧
      Function.Injective (fun i : Fin n => q ≫ orderedProjection p n i) ∧
      q (IsLocalRing.closedPoint k) ∈ W ∧
      ∀ d, q (IsLocalRing.closedPoint k) ∈ O d := by
  let : IsIntegral (orderedPower p n) := actual_orderedPower_integral k p n
  let : LocallyOfFiniteType (orderedGround p n) :=
    actual_orderedGround_locallyOfFiniteType p n
  let G : Option (Option δ) → (orderedPower p n).Opens := fun d =>
    match d with
    | none => W
    | some none => orderedDistinctOpen p n
    | some (some d) => O d
  have hG (d : Option (Option δ)) : G d ≠ ⊥ := by
    cases d with
    | none => exact hW
    | some d =>
      cases d with
      | none => exact hDistinct
      | some d => exact hO d
  obtain ⟨q,hq,hm⟩ :=
    actual_native_countable_open_rational_point k (orderedGround p n) G hG
  have hD : q (IsLocalRing.closedPoint k) ∈ orderedDistinctOpen p n :=
    hm (some none)
  refine ⟨q,hq,?_,hD,?_,hm none,fun d => hm (some (some d))⟩
  · intro i
    rw [Category.assoc,orderedProjection_ground,hq]
  · exact (actual_field_point_in_configuration_iff p n q
      (IsLocalRing.closedPoint k)).mp hD

end
end EPI.NativeOrderedCountableConfiguration
