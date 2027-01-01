import EPIPaperIEqualRayStrictNef
import EPIPaperICommonNefTenBoundary

/-! Scale a unit class without changing its signed or geometric nef test. -/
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


theorem scaled_ten {r : ℝ} (p : 0 < r)
    (u : ∀ j, 0 ≤ w j) (s : ∑ j, w j^2 = 1) :
    (r,fun j => r*w j) ∈ cone K (ten i) ↔ Coble.Nef v r (fun j => r*w j) := by
  rw [scaled K (ten i) p,ten_iff_signed i u s]
  have q (A : Div) : pairing r (fun j => r*w j) A = r * pairing 1 w A := by
    simp [pairing,mul_sub,Finset.mul_sum,mul_assoc]
  constructor
  · intro h A z
    rw [q]
    exact mul_nonneg p.le (h z)
  · intro h A z
    have e := h z
    rwa [q,mul_nonneg_iff_of_pos_left p] at e

def equal : Ten → ℝ := fun _ => (Real.sqrt 10)⁻¹

theorem equal_unit : ∑ j, equal j ^ 2 = 1 := by
  simp only [equal,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem nagata_iff_signed :
    (Real.sqrt 10,fun _ => 1) ∈ cone K (ten i) ↔ Coble.Nef v (Real.sqrt 10) (fun _ => 1) := by
  have g : 0 < Real.sqrt 10 := by positivity
  simpa only [equal,mul_inv_cancel₀ g.ne'] using
    scaled_ten i g (w:=equal) (fun _ => inv_nonneg.mpr g.le) equal_unit

end
end EPI.Incidence.Coble.GeometricNef
