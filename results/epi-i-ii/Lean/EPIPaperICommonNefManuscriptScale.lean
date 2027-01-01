import EPIPaperICommonNefExactCapIff

/-! Use the precise scale m=R/√10 of Proposition 9.1, also allowing zero input coordinates. -/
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
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)

variable {w : Ten → ℝ} {U : Set (Ten → ℝ)}
open EPI.Ten.Nagata EPI.Quartet.Asymptotic
variable {x : Ten → ℝ}

variable {r : ℝ}


def UniformAt (i : Function.Injective v) (x : Ten → ℝ) (r M : ℝ) : Prop :=
  ∀ m : Ten → ℕ, M ≤ BiranII.radius (realOrders m) / Real.sqrt 10 →
    BiranII.radius (x - unitOrder (realOrders m)) ≤ r → ∀ d : ℕ,
    (betti K (system (ten i) d m) 0 : ℤ) = max 0 (euler K (system (ten i) d m))

theorem scaled_positive {m : Ten → ℕ} (z : 0 < BiranII.radius (realOrders m))
    (p : ∀ j, 0 < unitOrder (realOrders m) j) : ∀ j, 0 < m j := by
  intro j
  have t := (div_pos_iff_of_pos_right z).mp (p j)
  unfold realOrders at t
  exact_mod_cast t

theorem Cap.full_scale (h : Cap i x r) : ∃ M : ℝ, 0 < M ∧ UniformAt i x r M := by
  obtain ⟨⟨M,t⟩,q⟩ := h
  have y : 0 < Real.sqrt 10 := by positivity
  refine ⟨max 1 (M / Real.sqrt 10),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro m l a d
  obtain ⟨l,u⟩ := max_le_iff.mp l
  have z : 0 < BiranII.radius (realOrders m) :=
    (div_pos_iff_of_pos_right y).mp (zero_lt_one.trans_le l)
  have e : unitOrder (realOrders m) ∈ closedCap x r := ⟨unit_order_norm _ z,a⟩
  rw [ten_chi]
  exact t m (scaled_positive z (q _ e).1) ((div_le_div_iff_of_pos_right y).mp u) e d

end
end EPI.Incidence.Coble.GeometricNef
