import EPIPaperICommonNefGeometricCone

/-! The actual effective-divisor inequalities extend to the closed set of directions. -/
namespace EPI.Incidence.Coble.GeometricNef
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
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

open scoped Classical
open Filter Topology EPI.Quartet.Asymptotic
variable (P : Marks ι X) {U : Set (ι → ℝ)}


theorem closed : IsClosed {w | Nef K P w} := by
  unfold Nef
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun I => isClosed_iInter fun _ => isClosed_le continuous_const ?_
  unfold along
  fun_prop

variable {K P} [X.IsProjectiveOver K] [IsIntegral X]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]

theorem ExactCone.nef (h : ExactCone K P U) (p : Standard K P) (a : w ∈ U) :
    Nef K P w := by
  have q := h.1.1 a
  exact p.positive (fun i => (q.1 i).le) ((sphere_equiv _).mp q.2) (h.tests a)

theorem ExactCone.nef_closure (h : ExactCone K P U) (p : Standard K P)
    (a : w ∈ closure U) : Nef K P w :=
  closure_minimal (t:={v | Nef K P v}) (fun _ l => h.nef p l) (closed K P) a

theorem proposition_9_2 (p : Standard K P) :
    (∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i ^ 2) = 1 →
      (Nef K P w ↔ EmptyTests K P w)) ∧
    (∀ U, ExactCone K P U → ∀ w ∈ closure U, Nef K P w) :=
  ⟨fun _ u s => p.criterion u s,fun _ h _ l => h.nef_closure p l⟩

end
end EPI.Incidence.Coble.GeometricNef
