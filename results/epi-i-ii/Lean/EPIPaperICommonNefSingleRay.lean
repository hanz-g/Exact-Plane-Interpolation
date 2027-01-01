import EPIPaperICommonNefContactCriterion

/-! An integral point on a positive unit ray has arbitrarily large positive multiples in the singleton compact set. -/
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

open EPI.Ten.Nagata EPI.Quartet.Asymptotic
variable {ι : Type*} [Fintype ι] {U : Set (ι → ℝ)} {w y : ι → ℝ}

variable {b : ι → ℕ} {d : ℕ}


theorem ray_multiple (a : w ∈ positiveSphere ι) (t : 0 < d)
    (r : realOrders b = (d:ℝ) • w) (M : ℝ) :
    ∃ k : ℕ, 2 ≤ k ∧ (∀ j, 0 < k*b j) ∧ M ≤ BiranII.radius (realOrders (fun j => k*b j)) ∧
      unitOrder (realOrders (fun j => k*b j)) = w := by
  obtain ⟨n,l⟩ := exists_nat_gt M
  let k := n+2
  have z : 0 < (k:ℝ)*d := by unfold k; positivity
  have e : realOrders (fun j => k*b j) = ((k:ℝ)*d) • w := by
    rw [mul_smul,← r]
    funext j
    simp only [realOrders,Nat.cast_mul,Pi.smul_apply,smul_eq_mul]
  have g : BiranII.radius (realOrders (fun j => k*b j)) = (k:ℝ)*d := by
    rw [e,radius_smul,abs_of_pos z,a.2,mul_one]
  refine ⟨k,by unfold k;omega,?_,?_,?_⟩
  · intro j
    have h : 0 < realOrders (fun j => k*b j) j := by
      rw [e,Pi.smul_apply,smul_eq_mul]
      exact mul_pos z (a.1 j)
    unfold realOrders at h
    exact_mod_cast h
  · rw [g]
    apply l.le.trans
    exact_mod_cast (show n ≤ k*d from
      (show n ≤ k by unfold k;omega).trans (Nat.le_mul_of_pos_right _ t))
  funext j
  rw [unitOrder,g,e,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ z.ne']

end
end EPI.Incidence.Coble.GeometricNef
