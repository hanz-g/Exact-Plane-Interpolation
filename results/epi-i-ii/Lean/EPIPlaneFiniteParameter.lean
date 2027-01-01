import EPIPlaneBoundedHilbert

/-! Powers of a uniformizer realize all finite lists of Taylor coefficients. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Crossing EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.Cusp
open EPIShared.ActualAtSitesMatrix BiranII Module
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K]

open TwoWeights ShortContact

open CentralJets EPI.Directional

open EPI.ActualNormalConnecting Transverse

open AlgebraicGeometry.Scheme.Modules
open EPI.PolynomialJet
open BiranII.NativeStandardProjectivePlaneIntegral

open TangentBase (ConormalPair conormal_pair)

open Germ
open EPI.Mixed Filter Topology


open EPI.Elliptic
open scoped TensorProduct
variable {v : Ten → K × K} {f s : Bin K}
variable {Y : Actual v slow s} {D : Div} {P : Powers} {z : ℚ}

open EPIPaperI.ActualInitialWeightIdeals PowerSeries
variable {n o i j : ℕ} {S : Type u} [Field S]

variable [Algebra K S]

open LinearMap
open MvPolynomial (totalDegree_mul totalDegree_mul_of_isDomain restrictTotalDegree mem_restrictTotalDegree)
open scoped TensorProduct
variable {d m r : ℕ}

def SimpleZero (z : PowerSeries S) : Prop :=
  PowerSeries.constantCoeff z = 0 ∧ PowerSeries.coeff 1 z ≠ 0

variable {z : PowerSeries S}

theorem SimpleZero.dvd (a : SimpleZero z) : PowerSeries.X ∣ z :=
  PowerSeries.X_dvd_iff.mpr a.1

theorem SimpleZero.ne (a : SimpleZero z) : z ≠ 0 := by
  intro e
  exact a.2 (by rw [e,map_zero])

theorem SimpleZero.diag (a : SimpleZero z) (j : ℕ) :
    PowerSeries.coeff j (z^j) ≠ 0 := by
  obtain ⟨u,w⟩ := a.dvd
  have t (k : ℕ) : PowerSeries.coeff k (z^k) = (PowerSeries.constantCoeff u)^k := by
    rw [w,mul_pow]
    simpa only [zero_add,PowerSeries.coeff_zero_eq_constantCoeff,map_pow] using
      PowerSeries.coeff_X_pow_mul (u^k) k 0
  have h := a.2
  rw [← pow_one z,t,pow_one] at h
  rw [t]
  exact pow_ne_zero j h

theorem SimpleZero.leading (a : SimpleZero z) {u : PowerSeries S}
    (c : PowerSeries.constantCoeff u ≠ 0) (j : ℕ) :
    PowerSeries.coeff j (u*z^j) ≠ 0 := by
  obtain ⟨g,h⟩ := a.dvd
  have p := a.diag j
  rw [h,mul_pow] at p ⊢
  have read (w : PowerSeries S) :
      PowerSeries.coeff j (PowerSeries.X ^ j * w) = PowerSeries.constantCoeff w := by
    simpa only [zero_add,PowerSeries.coeff_zero_eq_constantCoeff] using
      PowerSeries.coeff_X_pow_mul w j 0
  rw [read] at p
  rw [mul_left_comm,read,map_mul]
  exact mul_ne_zero c p

theorem SimpleZero.interpolate (a : SimpleZero z) {W : Submodule S (PowerSeries S)}
    {u : PowerSeries S} (c0 : PowerSeries.constantCoeff u ≠ 0)
    (p : ∀ j < r, u*z^j ∈ W) (v : ℕ → S) :
    ∃ x ∈ W, ∀ k < r, PowerSeries.coeff k x = v k := by
  induction r with
  | zero => exact ⟨0,W.zero_mem,by simp⟩
  | succ r ih =>
    obtain ⟨x,h,e⟩ := ih (fun j b => p j (by omega))
    let c := (v r - PowerSeries.coeff r x) / (PowerSeries.coeff r (u*z^r))
    refine ⟨x+c • (u*z^r),W.add_mem h (W.smul_mem _ (p r (by omega))),?_⟩
    intro k b
    rw [map_add,PowerSeries.coeff_smul,smul_eq_mul]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b) with t|rfl
    · rw [e k t,PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd a.dvd r) u) k t,mul_zero,add_zero]
    dsimp [c]
    rw [div_mul_cancel₀ _ (a.leading c0 _)]
    abel

end
end EPI.Incidence.Coble.SmoothingWithArcs
