import EPIPaperICommonNefOneMarking

/-! A smaller closed cap simultaneously has the asymptotic formula, square zero, membership in the actual nef frontier, and strict positive intersection with every integral Cartier curve. -/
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


def ExactAbove (i : Function.Injective v) (A : Set (Ten → ℝ)) (M : ℝ) : Prop :=
  ∀ m : Ten → ℕ, (∀ j, 0 < m j) → M ≤ BiranII.radius (realOrders m) →
    unitOrder (realOrders m) ∈ A → ∀ d : ℕ,
      (betti K (system (ten i) d m) 0 : ℤ) = max 0 (expected d m)

def Cap (i : Function.Injective v) (x : Ten → ℝ) (r : ℝ) : Prop :=
  (∃ M, ExactAbove i (closedCap x r) M) ∧
  ∀ w ∈ closedCap x r, (∀ j, 0 < w j) ∧ 3 < ∑ j, w j ∧
    Strict i 1 w ∧ (1,w) ∈ frontier (cone K (ten i)) ∧ 1 - (∑ j, w j^2) = 0

theorem cap_below [Infinite K] (h : ExactCone K (ten i) U)
    (a : x ∈ U) (s : 3 < ∑ j, x j) :
    ∃ r : ℝ, 0 < r ∧ Cap i x r := by
  obtain ⟨r,d,u⟩ := cap_inside h.1 a s
  have b : IsCompact (closedCap x r) := compact_sphere.inter_right
    (isClosed_le (continuous_radius.comp (continuous_const.sub continuous_id)) continuous_const)
  refine ⟨r,d,h.2 _ b (fun _ l => (u l).1),fun w e => ?_⟩
  obtain ⟨l,q⟩ := u e
  obtain ⟨m,y⟩ := geometric_rim i h (subset_closure l)
  exact ⟨(h.1.1 l).1,q,geometric_interior i h l q,m,sub_eq_zero.mpr y.symm⟩

theorem Cap.shrink {r t : ℝ} (c : Cap i x r) (l : t ≤ r) : Cap i x t := by
  have b : closedCap x t ⊆ closedCap x r := fun _ a => ⟨a.1,le_trans a.2 l⟩
  obtain ⟨⟨M,p⟩,q⟩ := c
  exact ⟨⟨M,fun m j t a => p m j t (b a)⟩,fun _ a => q _ (b a)⟩

end
end EPI.Incidence.Coble.GeometricNef
