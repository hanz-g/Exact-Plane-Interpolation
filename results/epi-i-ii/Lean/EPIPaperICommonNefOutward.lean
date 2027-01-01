import EPIPaperIDirectionalNefCone
import EPIPaperICommonNefLimit

/-! Uniform linear lower bound for the Euler characteristics of the rounded test systems. -/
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


def expected (t : ℕ) (m : ι → ℕ) : ℤ :=
  (tri (t+1):ℤ) - jetLength m

theorem expected_real (t : ℕ) (m : ι → ℕ) :
    2*(expected t m : ℝ) =
    ((t:ℝ)+1)*(t+2) - ∑ i, (m i:ℝ)*(m i+1) := by
  have e : 2*expected t m = (t+1:ℤ)*(t+2) - ∑ i, (m i:ℤ)*(m i+1) := by
    rw [expected,mul_sub]
    congr 1
    · exact_mod_cast tri_double (t+1)
    · exact_mod_cast jet_double m
  exact_mod_cast e

theorem expected_low (u : ∀ i, 0 ≤ w i) (s : ∑ i, w i ^ 2 = 1) (t : ℕ) :
    -(((5*(∑ i, w i)-3)/2)*t + 3*(Fintype.card ι : ℝ)) + 1 ≤
      (expected t (outward w t) : ℝ) := by
  have y := global_bound u s (fun i => (outward_lt u t i).2) (fun _ => 0)
  simp only [tsub_zero,Nat.cast_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero,add_zero] at y
  linarith [expected_real t (outward w t)]

end
end EPI.Incidence.Coble.GeometricNef
