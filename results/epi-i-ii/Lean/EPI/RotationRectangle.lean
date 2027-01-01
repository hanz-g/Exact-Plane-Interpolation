import EPI.RotationStable

/-! The same discrete data work in a full open rectangle of rational or real slopes abutting the nominal pair. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
open Filter Topology EPI.Moment.Line

namespace Problem

variable {r : Problem} {t : ℝ}

variable {μ : ℤ} {P : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ}

theorem Same.stable (u : r.Same μ P R) (w : r.Narrow) : r.Stable μ P R := by
  obtain ⟨δ,v,t⟩ := Metric.eventually_nhds_iff.mp w.long
  obtain ⟨ε,x,p⟩ := Metric.eventually_nhds_iff.mp (w.short μ)
  refine ⟨min δ ε,lt_min v x,fun l s e a h k => u.transfer (t ?_ e) (p ?_ k)⟩
  · rw [Real.dist_eq,abs_of_pos (sub_pos.mpr e)]
    linarith only [a,min_le_left δ ε]
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr k)]
  linarith only [h,min_le_right δ ε]

def Rational (r : Problem) (μ : ℤ) (P : Fin 3 → ℕ → ℤ) (R : ℕ → ℤ) :=
  ∀ ε : ℝ, 0 < ε → ∃ l s : ℚ, r.lam < (l:ℝ) ∧ (l:ℝ) < r.lam+ε ∧
    |(s:ℝ)-r.σ r.base| < ε ∧ r.Characters μ P R l s

theorem Stable.rational (h : r.Stable μ P R) : r.Rational μ P R := by
  intro ε y
  obtain ⟨δ,z,g⟩ := h
  have v := lt_min y z
  obtain ⟨l,a,b⟩ := exists_rat_btwn (show r.lam < r.lam+min ε δ by linarith only [v])
  obtain ⟨s,c,f⟩ := exists_rat_btwn (show r.σ r.base-min ε δ < r.σ r.base by linarith only [v])
  refine ⟨l,s,a,by linarith only [b,min_le_left ε δ],?_,g l s a ?_ ?_ f⟩
  · rw [abs_of_neg (sub_neg.mpr f)]
    linarith only [c,min_le_left ε δ]
  · linarith only [b,min_le_right ε δ]
  linarith only [c,min_le_right ε δ]

theorem Narrow.rectangle (w : r.Narrow) :
    ∃ c : r.Choice, r.Stable c.μ c.f.P c.f.R := by
  obtain ⟨c,g⟩ := w.fixed
  exact ⟨c,g.stable w⟩

end Problem

end
end EPI.Moment.Rotation
