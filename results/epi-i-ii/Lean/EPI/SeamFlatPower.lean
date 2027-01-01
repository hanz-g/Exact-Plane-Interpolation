import EPI.SeamFlatSaturated
import Mathlib.RingTheory.Flat.TorsionFree

/-! Over the original power series DVR, the cut-out scheme on this principal open is flat. -/
namespace EPI.Incidence.Coble.SeamFlat
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open PowerSeries

theorem flat_of_parameter [Algebra (PowerSeries K) R]
    (l : ∀ y : R, algebraMap (PowerSeries K) R X * y = 0 → y = 0) :
    Module.Flat (PowerSeries K) R := by
  have p (n : ℕ) (y : R) (r : algebraMap (PowerSeries K) R X ^ n * y = 0) : y = 0 := by
    induction n with
    | zero => simpa using r
    | succ n ih =>
      rw [pow_succ',mul_assoc] at r
      exact ih (l _ r)
  have b : Module.IsTorsionFree (PowerSeries K) R := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro t y h
    by_cases k : t = 0
    · exact Or.inl k
    right
    have a : IsUnit t.divXPowOrder :=
      isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr
        (mt constantCoeff_divXPowOrder_eq_zero_iff.mp k))
    rw [Algebra.smul_def,← X_pow_order_mul_divXPowOrder (f:=t),map_mul,map_pow,mul_assoc] at h
    exact (a.map (algebraMap (PowerSeries K) R)).mul_left_cancel ((p _ _ h).trans (mul_zero _).symm)
  infer_instance

abbrev Region (f g d : A) := Localization.Away (push f g d)

theorem Specialization.flat [IsDomain B] [Algebra (PowerSeries K) A]
    (l : Specialization σ (algebraMap (PowerSeries K) A X))
    (w : σ f ≠ 0) (t : DivisorTest (σ f) (σ g) (σ d)) :
    Module.Flat (PowerSeries K) (Region f g d) := by
  apply flat_of_parameter
  intro y e
  rw [IsScalarTower.algebraMap_apply (PowerSeries K) A (Region f g d),
      IsScalarTower.algebraMap_apply A (SliceRing f g) (Region f g d)] at e
  exact (l.clears w t).localize y e
end
end EPI.Incidence.Coble.SeamFlat
