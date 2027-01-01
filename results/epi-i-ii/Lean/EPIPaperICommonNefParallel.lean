import EPIPaperIStrictConeInterior
import EPIPaperICommonNefNagataStrict

/-! A ray test only on integral points. Arbitrarily chosen positive multiples can be used, separately for each representative. -/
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
variable {b : Ten → ℕ} {d : ℕ}


def NoParallel (v : Ten → K × K) (w : Ten → ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ b : Ten → ℕ, realOrders b = (d:ℝ) • w → planeDim b v (d+1) = 0

theorem parallel_iff :
    NoParallel v w ↔ ∀ d : ℕ, 0 < d → ∀ b : Ten → ℕ, realOrders b = (d:ℝ) • w →
        ∃ k : ℕ, 0 < k ∧ planeDim (fun j => k*b j) v (k*d+1) = 0 := by
  refine ⟨fun g d t b p => ⟨1,one_pos,by simpa using g d t b p⟩,?_⟩
  intro g d t b p
  obtain ⟨k,_,e⟩ := g d t b p
  by_contra! r
  have m : 0 < planeDim (fun j => k*b j) v (k*d+1) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      PlaneProduct.product (fun _ : Fin k => b) (fun _ => d) (fun _ => Nat.pos_of_ne_zero r)
  exact m.ne' e

theorem strict_excludes_parallel (s : ∑ j, w j^2 = 1) (r : StrictlyNef v 1 w) : NoParallel v w := by
  intro d t b e
  by_contra! g
  have y : Effective v (coords d b) := by
    refine ⟨Int.natCast_nonneg _,?_⟩
    rw [Coble.sections,orders]
    simpa only [coords,Int.toNat_natCast] using
      PlaneProduct.pos_iff.mp (Nat.pos_of_ne_zero g)
  have q := r y (fun l => t.ne' (by simpa [coords] using congrArg Prod.fst l))
  have a : ∑ j, w j * (b j:ℝ) = d := by
    change ∑ j, w j * realOrders b j = _
    simp only [e,Pi.smul_apply,smul_eq_mul,mul_left_comm (w _) (d:ℝ),← sq,← Finset.mul_sum,s,
      mul_one]
  simp [pairing,coords,a] at q

end
end EPI.Incidence.Coble.GeometricNef
