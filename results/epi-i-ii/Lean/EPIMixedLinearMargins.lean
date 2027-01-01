import EPIMixedSpeedWindow

/-! Both choices have room in the slow and fast rank estimates. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail Filter Topology

structure Margins (y : Data) (P : Powers) (z : ℚ) : Prop where
  lower : y.ts P < y.ef P z + y.es P z
  upper : y.ef P z + y.es P z < y.tf P - 1
  slow : 0 < y.es P z ∧ y.es P z < y.ts P
  half : 2*y.ts P < P.b
  fast : 0 < y.ef P z ∧ y.ef P z < P.a
  range : P.a < y.tf P - 3

theorem check_margins (y : Data) (P : Powers) (z : ℚ) (m : ℝ)
    (p : 0 < m) (u : m⁻¹ < ell0) (fa : (P.a:ℝ)/m < 5*ell0)
    (sb : 10*ell0 < (P.b:ℝ)/m) (f : 13*ell0 < (y.tf P:ℝ)/m)
    (s : 2.9*ell0 < (y.ts P:ℝ)/m ∧ (y.ts P:ℝ)/m < 3.1*ell0)
    (e : 2.95*ell0 < (y.ef P z:ℝ)/m ∧ (y.ef P z:ℝ)/m < 2.98*ell0)
    (k : y.ef P z < P.a)
    (d : 3.4*ell0 < y.deficit P/m ∧ y.deficit P/m < 5.6*ell0) : Margins y P z := by
  rw [← Data.split y P z] at d
  rw [← one_div] at u
  simp only [div_lt_iff₀ p,lt_div_iff₀ p] at u fa sb f s e d
  have v : 0 < ell0*m := mul_pos ell_pos p
  refine ⟨?_,?_,⟨?_,?_⟩,?_,⟨?_,k⟩,?_⟩
  all_goals
    apply (Int.cast_lt (R:=ℝ)).mp
    push_cast
    linarith

variable {ι : Type*} {l : Filter ι} {y : ι → Data} {m : ι → ℝ}

theorem Tends.band (h : Tends l y m) (j : ι → Bool) :
    ∀ᶠ i in l, 3.4*ell0 < (y i).deficit ((y i).pick (m i) (j i)) / m i ∧
      (y i).deficit ((y i).pick (m i) (j i)) / m i < 5.6*ell0 := by
  have t : 0 < 0.1*ell0 := by linarith [ell_pos]
  filter_upwards [(h.change j).eventually (lt_mem_nhds (neg_neg_of_pos t)),
    (h.change j).eventually_lt_const t] with i u v
  obtain ⟨a,b⟩ := (y i).offset_bounds (m i) (j i)
  have c := mul_le_mul_of_nonneg_right a ell_pos.le
  have w := mul_lt_mul_of_pos_right b ell_pos
  constructor <;> linarith

end
end EPI.Mixed
