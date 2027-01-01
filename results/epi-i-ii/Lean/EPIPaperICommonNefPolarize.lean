import EPIPaperICommonNefFromEmpty

/-! The standard Euler polynomial determines the pairing on the marked sublattice. -/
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
variable [X.IsProjectiveOver K] [IsIntegral X] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]
    (P : Marks ι X) {I : X.IdealSheafData}


theorem polarize (t d : ℕ) (m b : ι → ℕ) :
    expected (t+d) (m+b) - expected t m - expected d b + expected 0 (0 : ι → ℕ) =
      (t:ℤ)*d - ∑ i, (m i:ℤ)*b i := by
  have u (i : ι) : ((m+b) i:ℝ)*((m+b) i+1:ℝ) =
      (m i:ℝ)*(m i+1) + (b i:ℝ)*(b i+1) + 2*((m i:ℝ)*b i) := by
    simp only [Pi.add_apply,Nat.cast_add]
    ring
  have p := expected_real (t+d) (m+b)
  simp only [u, Finset.sum_add_distrib,← Finset.mul_sum,Nat.cast_add] at p
  have z := expected_real 0 (0 : ι → ℕ)
  simp only [Pi.zero_apply,Nat.cast_zero,zero_mul,Finset.sum_const_zero] at z
  have e : (expected (t+d) (m+b) : ℝ) - expected t m - expected d b +
      expected 0 (0 : ι → ℕ) = (t:ℝ)*d - ∑ i, (m i:ℝ)*b i := by
    linarith [expected_real t m,expected_real d b]
  exact_mod_cast e

variable {K P}

theorem Standard.pair (h : Standard K P) (t d : ℕ) (m b : ι → ℕ) :
    classIntersectionNumber K X (system P t m) (system P d b) =
      (t:ℤ)*d - ∑ i, (m i:ℤ)*b i := by
  have e := TwoWeights.Lattice.difference K (system P 0 0) (system P t m) (system P d b)
  rw [empty_coordinates,one_mul,one_mul,one_mul,← add_system] at e
  rw [← e,← empty_coordinates P]
  change euler K _ - euler K _ - euler K _ + euler K _ = _
  rw [(h _ _).1,(h _ _).1,(h _ _).1,(h _ _).1,polarize]

end
end EPI.Incidence.Coble.GeometricNef
