import BiranIIJetTaylor
import BiranIIChartRank
import BiranIIMoving

/-! Actual jets on a differential chart from a linear family of functions.
    The generic moving rows are their pullback to the very same arcs. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K A V U ι : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V]
  (T : Frame K A) (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A)
  (u : U) (n : ι → ℕ) (q : ι → K × K)

def chartSymbol (j : ℕ) : V →ₗ[K] Layer K j :=
  (chartTaylor T (ev u) j).comp C

def chartJets (x : ι → U) : V →ₗ[K] Targets K n :=
  LinearMap.pi fun i => LinearMap.pi fun j => chartSymbol T ev C (x i) j.val

variable [Fintype ι]

theorem chart_regular (v : V) :
    vectorArc ev (chartMove T (ev u) ∘ q)
      (fun x => chartJets T ev C n x v)
      (fun r => movingJet (chartSymbol T ev C u) n q r v) := by
  apply regular_arc_pi
  intro i
  apply regular_arc_pi
  intro j
  apply regular_arc_pi
  intro l
  apply regular_arc_scalar
  let a := chartPartial T l.val l.rev.val (C v)
  refine ⟨MvPolynomial.X (i,a),fun x => chart_eval_x ev x i a,?_⟩
  intro r
  rw [chart_arc_x]
  exact jet_taylor T (q i) (ev u) r j.val (C v) l

variable [FiniteDimensional K V]

theorem chart_bound
    (h : ∀ a, (∀ z, ev z a = 0) → a = 0) (hq : Function.Injective q) :
    principalOn (chartEval ev) (fun x : ι → U => Function.Injective x ∧
      finrank K (ker (chartJets T ev C n x)) ≤ finrank (FractionRing (PowerSeries K))
        (ker (genericMap (FractionRing (PowerSeries K))
          (movingJet (chartSymbol T ev C u) n q)))) := by
  let _ : Nonempty U := ⟨u⟩
  exact labelled_open ev (chartMove T (ev u) ∘ q) (FractionRing (PowerSeries K))
    h ((chart_move_injective T (ev u)).comp hq) _ _ (chart_regular T ev C u n q)

end
end BiranII
