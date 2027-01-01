import EPIEllipticUniformAmplification
import EPIEllipticLimitDeterminant

/-! The two actual limiting determinants for every labeling, with either sign of each square root. -/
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

open scoped Classical

theorem norm_eq (v : AbsoluteValue Fld ℝ) {a b : Fld} (e : a^2 = b^2) : v a = v b := by
  have h := congrArg v e
  rw [map_pow,map_pow] at h
  nlinarith [v.nonneg a,v.nonneg b]

def Both (D : Coble.Div) (a : ℤ) (n : ℕ) (z : ℝ) : Prop :=
  ∀ (σ : Fin 9 → Fin 9) (A B X : Fld),
    A^2 = scalar D n σ ^ 2 → B^2 = scalar D (n+1) σ ^ 2 → X^2 = traceParam^2 →
    (limiting n (n-(numbers D).x) (lower a (numbers D).x n z) A X).det ≠ 0 ∧
    (limiting (n+1) (n+1-(numbers D).x) (higher a (numbers D).x n z) B X).det ≠ 0

variable {ι : Type*} {l : Filter ι} {q : ι → Coble.Div} {m : ι → ℝ}
    {u : ℝ} {n : ι → ℤ}

theorem model_determinants (h : Along l q m r (fun _ => 1)) :
    ∀ᶠ i in l, ∀ (a : ℤ) (n : ℕ) (z : ℝ), (n:ℝ)+1 ≤ 0.095*m i →
      Tests a (numbers (q i)).x n z → Both (q i) a n z := by
  obtain ⟨v,hv⟩ := model_expands
  filter_upwards [uniform_growth h hv traceParam] with i g
  intro a n z b t σ A B X hA hB hX
  apply determinant_pair t v
  · rw [norm_eq v hX,norm_eq v hA]
    simpa only [Int.cast_natCast] using g σ n (by push_cast; linarith)
  · rw [norm_eq v hX,norm_eq v hB]
    simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one] using
      g σ (n+1) (by push_cast; exact b)

theorem whole_interval {c : ℝ} (hc : 0.41 ≤ c) :
    (10-3*r)/(11*c+1) < 0.095 := by
  apply (div_lt_iff₀ (by linarith : 0 < 11*c+1)).mpr
  linarith [root_bounds.1]

theorem at_centre : β < 0.095 := by
  rw [elliptic_centre.2.2]
  exact whole_interval elliptic_centre.1.le

end
end EPI.Elliptic
