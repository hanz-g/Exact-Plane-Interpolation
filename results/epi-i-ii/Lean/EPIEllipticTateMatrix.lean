import EPIEllipticTatePartner
import Mathlib.RingTheory.PowerSeries.Inverse

/-! The full formal orbit matrix specializes to the limiting one, so its determinant is a unit. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {t : ℕ} {k : ℕ}

open PowerSeries
variable {L : (PowerSeries K)ˣ} {ξ : PowerSeries K}

def series (n : ℕ) (h N : ℤ) (l : ℕ → ℤ) (v : ℤ) (d j k : ℕ)
    (L : (PowerSeries K)ˣ) (ξ : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun t => ∑ᶠ y, coeff t (term n h N l v d j k L ξ y)

def full (n : ℕ) (h N : ℤ) (l : ℕ → ℤ) (L : (PowerSeries K)ˣ) (ξ : PowerSeries K) :
    Matrix (Index n l) (Index n l) (PowerSeries K) :=
  fun r c => series n h N l (freq N l c.1 c.2) c.1 r.1 r.2.val L ξ

theorem specialize (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (L : (PowerSeries K)ˣ) (ξ : PowerSeries K) :
    constantCoeff.mapMatrix (full n h N l L ξ) =
      limiting n N l (constantCoeff L.val) (constantCoeff ξ) := by
  ext r c
  change constantCoeff (series n h N l (freq N l c.1 c.2) c.1 r.1 r.2.val L ξ) = _
  rw [series,constantCoeff_mk,coeff_zero_eq_constantCoeff,
    first_terms b p m (label_props b N c.1 c.2) r,limiting_entries b]

theorem full_unit (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (z : (limiting n N l (constantCoeff L.val) (constantCoeff ξ)).det ≠ 0) :
    IsUnit (full n h N l L ξ).det := by
  rw [isUnit_iff_constantCoeff,RingHom.map_det,specialize b p m,isUnit_iff_ne_zero]
  exact z

theorem full_injective (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (z : (limiting n N l (constantCoeff L.val) (constantCoeff ξ)).det ≠ 0) :
    Function.Injective (full n h N l L ξ).mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (full_unit b p m z))

end
end EPI.Elliptic
