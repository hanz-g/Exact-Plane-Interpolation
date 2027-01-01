import EPI.CobleOnRoot

/-! One auxiliary linear system works for all required twists. The construction uses large plane degree and fixed coefficients at the ten marks. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Module
variable {f : R K} {z : Div}

theorem Actual.window (u : Actual v a f) (r : Root a) (inj : Function.Injective v)
    (l : 3 ≤ z.1) (p : norm z = pair z a) (g : 0 ≤ norm z) :
    ∃ b n, Window v a z f b n := by
  let m (i : Ten) := a.2 i + |z.2 i| + 1
  have m₁ (i : Ten) : a.2 i ≤ m i := by unfold m;have := abs_nonneg (z.2 i);omega
  have m₂ (i : Ten) : a.2 i ≤ (m+m) i := by
    rw [Pi.add_apply]
    have := m₁ i
    have := u.positive i
    omega
  have m₃ (i : Ten) : a.2 i ≤ (m + canonical.2) i := by
    change a.2 i ≤ a.2 i + |z.2 i| + 1 + -1
    have := abs_nonneg (z.2 i)
    omega
  have m₄ (i : Ten) : a.2 i ≤ (m + canonical.2 + z.2) i := by
    change a.2 i ≤ a.2 i + |z.2 i| + 1 + -1 + z.2 i
    have := neg_le_abs (z.2 i)
    omega
  obtain ⟨s,hs,t⟩ := u.restricted_high r inj m₁
  obtain ⟨s₂,hs₂,t₂⟩ := u.restricted_high r inj m₂
  obtain ⟨s₃,hs₃,t₃⟩ := u.restricted_high r inj m₃
  obtain ⟨s₄,hs₄,t₄⟩ := u.restricted_high r inj m₄
  let c := ∑ i, m i * a.2 i
  let d := s+s₂+s₃+s₄+3+|c|+a.1
  let b : Div := (d,m)
  have e := u.effective.positive r
  have j := le_abs_self c
  have h := abs_nonneg c
  have q : 3 ≤ d := by unfold d;omega
  have y : a.1 ≤ pair b a := by
    change a.1 ≤ d*a.1-c
    have x : a.1 + c ≤ d := by unfold d;omega
    nlinarith
  have x₀ := t b rfl (show s ≤ d by unfold d;omega)
  have x₁ := t (b-plane) (by simp [plane,b]) (show s ≤ d-1 by unfold d;omega)
  have x₂ := t₂ (b+b) rfl (show s₂ ≤ d+d by unfold d;omega)
  have x₃ := t₃ (b+canonical) rfl (show s₃ ≤ d + -3 by unfold d;omega)
  have x₄ := t₄ (b+canonical+z) rfl (show s₄ ≤ d + -3+z.1 by unfold d;omega)
  rw [sub_eq_add_neg,pair_add,pair_neg,plane_pair] at x₁
  rw [pair_add] at x₂
  have ca : pair canonical a = 0 := (commute _ _).trans r.orth
  rw [pair_add,ca] at x₃
  rw [pair_add,pair_add,ca,← p] at x₄
  refine ⟨b,(pair b a).toNat,q,by omega,by omega,by omega,by omega,by omega,?_⟩
  rw [sub_eq_add_neg]
  omega

end
end EPI.Incidence.Coble
