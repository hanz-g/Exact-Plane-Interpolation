import EPIPaperICommonNefCap

/-! Equivalence of the two critical degree tests with the uniform formula and a strictly nef closed cap on one very general blowup. -/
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

open Filter Topology


theorem above_direction {r M : ℝ} (z : 0 < r)
    (h : ExactAbove i (closedCap x r) M) :
    sequenceRank x := by
  intro n d m a b _
  have t := continuous_radius.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=x)).sub b)
  rw [sub_self,show BiranII.radius (0 : Ten → ℝ) = 0 by simp [BiranII.radius]] at t
  filter_upwards [a.eventually (eventually_ge_atTop M),t.eventually (gt_mem_nhds z)] with l e g
  have q : unitOrder (realOrders (n l)) ∈ positiveSphere _ :=
    normalize_positive fun j => Nat.cast_pos.mpr (m l j)
  have c := h (n l) (m l) e ⟨q.2,le_of_lt g⟩ (d l)
  rw [ten_sections,expected] at c
  exact (genericDim_le _ v _).trans (by omega)

theorem cap_iff [CharZero K] (g : EPI.Ten.VeryGeneral v)
    (a : x ∈ positiveSphere _) (s : 3 < ∑ j, x j) :
    sequenceRank x ↔ ∃ r : ℝ, 0 < r ∧ Cap g.inj x r := by
  constructor
  · intro t
    obtain ⟨U,k,h,_⟩ := cone_of_sequence K a t
    exact cap_below g.inj (exact_of_generic g.inj h g.minimum) k s
  rintro ⟨r,z,⟨M,h⟩,_⟩
  exact above_direction g.inj z h

theorem equal_cap_iff [CharZero K] (g : EPI.Ten.VeryGeneral v) :
    sequenceRank equalUnit ↔ ∃ r : ℝ, 0 < r ∧ Cap g.inj equalUnit r :=
  cap_iff g equal_pos equal_sum

end
end EPI.Incidence.Coble.GeometricNef
