import EPIPaperICommonNefManuscriptScale

/-! Proposition 9.1 on a prescribed ten-point surface. The converse needs just one marking, even in positive characteristic. -/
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


def LargeScale (i : Function.Injective v) (x : Ten → ℝ) : Prop :=
  ∃ r M : ℝ, 0 < r ∧ ∀ m : Ten → ℕ, M ≤ BiranII.radius (realOrders m) / Real.sqrt 10 →
    BiranII.radius (x - unitOrder (realOrders m)) < r → ∀ d : ℕ,
    (betti K (system (ten i) d m) 0 : ℤ) = max 0 (euler K (system (ten i) d m))

theorem LargeScale.necessary (h : LargeScale i x) : sequenceRank x := by
  obtain ⟨r,M,t,h⟩ := h
  apply above_direction i (M:=M * Real.sqrt 10) (half_pos t)
  intro m _ u e d
  have l := h m ((le_div_iff₀ (by positivity : 0 < Real.sqrt 10)).mpr u)
    (lt_of_le_of_lt e.2 (half_lt_self t)) d
  rwa [ten_chi] at l

theorem Cap.large {r : ℝ} (t : 0 < r) (h : Cap i x r) : LargeScale i x := by
  obtain ⟨M,_,q⟩ := h.full_scale i
  exact ⟨r,M,t,fun m l e d => q m l e.le d⟩

theorem proposition_9_1_iff [CharZero K] (g : EPI.Ten.VeryGeneral v) :
    LargeScale g.inj equalUnit ↔ sequenceRank equalUnit := by
  refine ⟨LargeScale.necessary _,fun t => ?_⟩
  obtain ⟨r,l,h⟩ := (equal_cap_iff g).mp t
  exact h.large _ l

end
end EPI.Incidence.Coble.GeometricNef
