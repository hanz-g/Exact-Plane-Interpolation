import EPIPaperIFastDirection

/-! In the fast window the second and third cumulative floors are 4 and 7 in both tests. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Normal
variable {K : Type*} [Field K]

open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)

open PowerSeries Module
variable {D : Coble.Div} {A : Powers} {z : ℚ}

variable {n o j : ℕ} {a b c d : PowerSeries K}

open EPI.Incidence.Coble.SmoothingWithArcs

theorem reciprocal_window (t : FastData D A z) : 7/3 < (z:ℝ)⁻¹ ∧ (z:ℝ)⁻¹ < 5/2 := by
  have h := t.window.1
  have k := t.window.2.1
  have w := t.window.2.2.2.1
  have b : A.ratio < 2.472 := by linarith
  have p : 0 < (z:ℝ) := by linarith only [t.contact.lower]
  have u : 0 < A.ratio := by linarith
  unfold slack at k w
  constructor
  · rw [← one_div,lt_div_iff₀ p]
    have v := (mul_lt_mul_iff_right₀ u).mp
      (show A.ratio * ((z:ℝ)*A.ratio) < A.ratio*1 by linarith)
    nlinarith
  rw [inv_lt_iff_one_lt_mul₀ p]
  by_contra! a
  have l := mul_le_mul_of_nonneg_right (show (z:ℝ) ≤ 2/5 by linarith) (sq_nonneg A.ratio)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr b.le)]

theorem drop_row (t : FastData D A z) (o : ℕ) (r : o ≤ 1) :
    fastRows A z o (2-o) = A.b-4 ∧ fastRows A z o (3-o) = A.b-7 := by
  have v := reciprocal_window t
  have h (k : ℕ) (l : o ≤ k) : (o:ℝ)+(↑(k-o:ℕ):ℝ) = k := by
    rw [Nat.cast_sub l];ring
  unfold fastRows rows
  rw [h 2 (by omega),h 3 (by omega)]
  have p : ⌊(↑(2:ℕ):ℝ)*(z:ℝ)⁻¹⌋ = 4 := Int.floor_eq_iff.mpr (by
    norm_num; constructor <;> linarith)
  have q : ⌊(↑(3:ℕ):ℝ)*(z:ℝ)⁻¹⌋ = 7 := Int.floor_eq_iff.mpr (by
    norm_num; constructor <;> linarith)
  rw [p,q]
  exact ⟨rfl,rfl⟩

end
end EPI.Elliptic
