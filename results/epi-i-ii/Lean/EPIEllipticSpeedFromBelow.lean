import EPIEllipticConeTorus

/-! All quotient exponents at any real speed admit one rational representative, retaining boundary floors exactly. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Normal
open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)
open Module LinearMap PowerSeries EPI.Incidence.Coble.SmoothingWithArcs
open scoped LaurentSeries
variable {K : Type*} [Field K] {D : Coble.Div} {a : ℤ} {z : ℝ} {n : ℕ}

theorem floors_from_below (b : ℕ) (h : 0 < z) :
    ∃ v : ℚ, 0 < (v:ℝ) ∧ (v:ℝ) ≤ z ∧
      ∀ j : ℕ, j ≤ b → ⌊(v:ℝ)*j⌋ = ⌊z*j⌋ := by
  induction b with
  | zero =>
    obtain ⟨v,p,g⟩ := exists_rat_btwn h
    exact ⟨v,p,g.le,fun j e => by simp [Nat.eq_zero_of_le_zero e]⟩
  | succ b ih =>
    obtain ⟨v,p,g,f⟩ := ih
    let d : ℚ := (⌊z*(b+1:ℝ)⌋ : ℚ)/(b+1:ℚ)
    have e : (d:ℝ) = ⌊z*(b+1:ℝ)⌋/(b+1:ℝ) := by simp [d]
    have u : (d:ℝ) ≤ z := by
      rw [e,div_le_iff₀ (by positivity : 0 < (b+1:ℝ))]
      exact Int.floor_le _
    have l : (v:ℝ) ≤ ((max v d:ℚ):ℝ) := by rw [Rat.cast_max]; exact le_max_left _ _
    have r : ((max v d:ℚ):ℝ) ≤ z := by rw [Rat.cast_max]; exact max_le g u
    refine ⟨max v d,p.trans_le l,r,fun j t => le_antisymm
      (Int.floor_mono (mul_le_mul_of_nonneg_right r (Nat.cast_nonneg j))) ?_⟩
    by_cases a : j ≤ b
    · rw [← f j a]
      exact Int.floor_mono (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg j))
    rw [show j=b+1 by omega,Nat.cast_add_one,Int.le_floor,
      ← div_le_iff₀ (by positivity : 0 < (b+1:ℝ)),← e,Rat.cast_max]
    exact le_max_right _ _

end
end EPI.Elliptic
