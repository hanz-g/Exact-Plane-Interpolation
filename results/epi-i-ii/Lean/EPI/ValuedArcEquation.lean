import EPI.MarkedSliceResult
import Mathlib.RingTheory.Valuation.LocalSubring

/-! An algebraic element over the Laurent field satisfies an equation with integral coefficients and at least one unit coefficient. This works before choosing any valuation extension. -/
namespace EPI.Incidence.Coble.ValuedArc
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}

open Polynomial

def poly (v : Fin n → A) := ∑ i, C (v i) * X ^ i.val

theorem poly_coeff (v : Fin n → A) (i : Fin n) : (poly v).coeff i.val = v i := by
  simp [poly,Fin.val_inj]

theorem poly_eval (v : Fin n → A) (f : A →+* B) (x : B) :
    eval₂ f x (poly v) = ∑ i, f (v i) * x ^ i.val := by
  simp only [poly,eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]

theorem relation (x : Geometric K) :
    ∃ p : Polynomial (PowerSeries K), (∃ n, p.coeff n = 1) ∧
      eval₂ (genericMap K) x p = 0 := by
  obtain ⟨p,h,r⟩ := Algebra.IsAlgebraic.isAlgebraic (R:=Laurent K) x
  let y := fun i : Fin (p.natDegree+1) => p.coeff i.val
  have g : y ≠ 0 := by
    intro t
    have l : p.coeff p.natDegree = 0 := congrFun t ⟨_,Nat.lt_succ_self _⟩
    rw [coeff_natDegree] at l
    exact (leadingCoeff_ne_zero.mpr h) l
  obtain ⟨d,v,b,i,l⟩ := primitive_vector y g
  refine ⟨poly v,⟨i.val,(poly_coeff _ _).trans l⟩,?_⟩
  let φ := algebraMap (Laurent K) (Geometric K)
  change eval₂ φ x p = 0 at r
  rw [eval₂_eq_sum_range,← Fin.sum_univ_eq_sum_range] at r
  rw [poly_eval]
  calc
    _ = φ d * ∑ i : Fin (p.natDegree+1), φ (y i) * x ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change φ (algebraMap (PowerSeries K) (Laurent K) (v i)) * _ = _
      rw [b,map_mul,mul_assoc]
    _ = 0 := by unfold y;rw [r,mul_zero]

end
end EPI.Incidence.Coble.ValuedArc
