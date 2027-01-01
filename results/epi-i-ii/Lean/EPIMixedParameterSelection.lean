import EPIMixedLinearMargins

/-! Numerical part of Proposition 4.1 in the coordinates k, e, x. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail Filter Topology

variable {ι : Type*} {l : Filter ι} {y : ι → Data} {m : ι → ℝ}

theorem Tends.margins (h : Tends l y m) (j : ι → Bool) :
    ∀ᶠ i in l, let P := (y i).pick (m i) (j i)
               Margins (y i) P ((y i).velocity P) := by
  have p := h.near j
  have ef := h.fast_scale p
  have ts := h.ts p
  have tf := h.tf p
  obtain ⟨_,s,e,r,b,a⟩ := split_margins
  have v := ell_pos
  have f : share*α < α := mul_lt_of_lt_one_left alpha_pos s
  filter_upwards [h.pos,h.inv.eventually_lt_const v,p.a.eventually_lt_const a,
    p.b.eventually (lt_mem_nhds b),tf.eventually (lt_mem_nhds (show 13*ell0 < 14*ell0 by linarith)),
    ts.eventually (lt_mem_nhds (show 2.9*ell0 < 3*ell0 by linarith)),
    ts.eventually_lt_const (show 3*ell0 < 3.1*ell0 by linarith),
    ef.eventually (lt_mem_nhds e),ef.eventually_lt_const r,ef.eventually_lt p.a f,
    h.band j] with i hm u ha hb x k z g t d l
  refine check_margins _ _ _ _ hm u ha hb x ⟨k,z⟩ ⟨g,t⟩ ?_ l
  exact Int.cast_lt.mp ((div_lt_div_iff_of_pos_right hm).mp d)

structure Chosen (y : Data) (P : Powers) (z : ℚ) (m w c : ℝ) : Prop where
  even : 2 ∣ P.a
  low : 13 ≤ y.k-11*P.a-P.b
  high : y.k-11*P.a-P.b ≤ 50
  contact : Contact P z
  margins : Margins y P z
  separated : Separated y P m w c

theorem Tends.chosen (h : Tends l y m) (w : ι → ℝ) {c : ℝ} (hc : c < 1/2) :
    ∀ᶠ i in l, let P := (y i).powers (m i) (w i)
               Chosen (y i) P ((y i).velocity P) (m i) (w i) c := by
  let j i := (y i).which (m i) (w i)
  filter_upwards [h.contact (h.powers w),h.margins j,h.separated w hc] with i a b d
  obtain ⟨e,v,u,_⟩ := lattice_eq (y i).k ((y i).step (m i) (j i))
  exact ⟨e,v,u,a,b,d⟩

end
end EPI.Mixed
