import EPIEllipticTateLineMirrorSequence

/-! The determinant has exactly two zero classes on the double cover, and a one-step multiplier independent of the theta product constant. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}


omit [CompleteSpace K] [IsUltrametricDist K] in
theorem det_step (q p z : Kˣ) : det q p (q*z) = ↑(-p*z⁻¹) * det q p z := by
  simp only [det,left_step,right_step,Units.val_mul,Units.val_neg,Units.val_one]
  ring

theorem det_zero (hq : ‖(q : K)‖ < 1) (hp : cl q p ≠ 1) (h₂ : (2:K) ≠ 0) (z : Kˣ) :
    det q p z = 0 ↔ cl (q^2) z = cl (q^2) (p/q) ∨ cl (q^2) z = cl (q^2) p := by
  obtain ⟨r,hr,e⟩ := det_formula hq hp h₂
  rw [e,mul_eq_zero,mul_eq_zero,or_iff_right hr,theta_zero (sq_lt hq),theta_zero (sq_lt hq)]

theorem det_away (hq : ‖(q : K)‖ < 1) (hp : cl q p ≠ 1) (h₂ : (2:K) ≠ 0) :
    ∃ s : Finset (Point (q^2)), ∀ z, cl (q^2) z ∉ s → det q p z ≠ 0 := by
  classical
  refine ⟨{cl (q^2) (p/q),cl (q^2) p},fun z hz => ?_⟩
  rw [Ne,det_zero hq hp h₂]
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hz

end
end EPI.Elliptic.TateLine
