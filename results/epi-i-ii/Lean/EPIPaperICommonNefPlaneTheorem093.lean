import EPIPaperICommonNefPlaneStrict093
import EPIPaperICommonNefPlaneTower093

/-! I, 9.2. The full test and the open-cone consequence on actual plane blowups. -/

namespace EPI.Incidence.Coble.GeometricNef.Points
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
open Filter Topology
open EPI.Directional EPI.Quartet.Asymptotic BiranII
open scoped Classical
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

section
/-! I, 9.2. Identify the marks of the plane without making choices of coordinates. -/
open TauCeti.AlgebraicGeometry (BlowupTower)
open TauCeti.AlgebraicGeometry.BlowupTower
open TopologicalSpace AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
variable {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ} {Z : Scheme.{u}}
variable [IsAlgClosed K] (hV : Module.finrank K V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule K V)) n Z)
  (hT : IsRegularPointTower _ T)
  [Z.Over (Spec (.of K))] [T.toBase.IsOver (Spec (.of K))]

/-- All line systems throughout a tower, using total transforms for the earlier marks. -/
def towerMarks : Marks (Fin n) Z :=
  marksOf (marked_plane K hV T hT).2.2.2.choose

theorem tower_system (d : ℕ) (m : Fin n → ℕ) :
    system (towerMarks K hV T hT) d m =
      totalClass (line K V) T (d:ℤ) (fun i => (m i:ℤ)) := by
  rw [towerMarks,system_eq]
  exact (marked_plane K hV T hT).2.2.2.choose_spec _ _

theorem tower_unique (P : Marks (Fin n) Z)
    (e : ∀ d m, system P d m = totalClass (line K V) T (d:ℤ) (fun i => (m i:ℤ))) :
    P = towerMarks K hV T hT := by
  apply DFunLike.ext
  rintro ⟨d,m⟩
  exact congrArg Additive.ofMul ((e d m).trans (tower_system K hV T hT d m).symm)
end

section
/-! I, 9.2. The point version of the proposition on actual plane blowups. -/
open TauCeti.AlgebraicGeometry (BlowupTower)
open TauCeti.AlgebraicGeometry.BlowupTower
open TopologicalSpace AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
variable {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ} {Z : Scheme.{u}}
variable [IsAlgClosed K] (hV : Module.finrank K V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule K V)) n Z)
  (hT : IsRegularPointTower _ T)
  [Z.Over (Spec (.of K))] [T.toBase.IsOver (Spec (.of K))]

/-- The fourth test, nefness on the closure, and strictness on the stated open region.
No general-position hypotheses are needed. -/
theorem proposition_9_2_plane :
    let P := towerMarks K hV T hT
    (∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i ^ 2) = 1 →
      (Nef K P w ↔ EmptyTests K P w)) ∧
    (∀ U, ExactCone K P U →
      (∀ w ∈ closure U, Nef K P w) ∧
      (∀ w ∈ U, 3 < ∑ i, w i → ∀ (I : Z.IdealSheafData) [IsIntegral I.subscheme]
        (c : I.IsEffectiveCartier), 0 < along K P (divisor c) w)) := by
  have h := marked_plane K hV T hT
  have := h.1
  have := h.2.1
  have := h.2.2.1
  have := SmoothOfRelativeDimension.smooth 2 (Z ↘ Spec (.of K))
  have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (Z ↘ Spec (.of K))
  have d := TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (Z ↘ Spec (.of K)) (n:=2)
  let Y := h.2.2.2.choose
  exact ⟨fun _ a q => point_tests Y a q d, fun _ e =>
    ⟨fun _ a => cone_closure Y d e a, fun _ a s I _ c => strict_interior Y d e a s I c⟩⟩
end

end
end EPI.Incidence.Coble.GeometricNef.Points
