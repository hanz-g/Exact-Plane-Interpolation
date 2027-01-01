import EPIMixedResidualSeparation

/-! Simultaneous Euler margins for arbitrary original Euler term, even unbounded on the linear scale. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail Filter Topology

def Data.powers (y : Data) (m w : ℝ) := y.pick m (y.which m w)

def Separated (y : Data) (P : Powers) (m w c : ℝ) : Prop :=
  c*ell0*m < |w+y.deficit P-y.tf P+1| ∧ c*ell0*m < |w+y.deficit P-y.ts P|

theorem distance {x a m c : ℝ} (p : 0 < m) (h : ell0/2 ≤ |x|)
    (t : |a/m - x| < (1/2-c)*ell0) :
    c*ell0*m < |a| := by
  rw [← lt_div_iff₀ p,show |a|/m = |a/m| by rw [abs_div,abs_of_pos p]]
  have e := abs_sub_le x (a/m) 0
  rw [sub_zero,sub_zero,abs_sub_comm x] at e
  linarith

variable {ι : Type*} {l : Filter ι} {y : ι → Data} {m : ι → ℝ}

theorem Tends.separated (h : Tends l y m) (w : ι → ℝ) {c : ℝ} (d : c < 1/2) :
    ∀ᶠ i in l, Separated (y i) ((y i).powers (m i) (w i)) (m i) (w i) c := by
  let j i := (y i).which (m i) (w i)
  have p := h.near j
  have u := ((h.change j).sub ((h.tf p).sub_const (14*ell0))).add h.inv
  have v := (h.change j).sub ((h.ts p).sub_const (3*ell0))
  simp only [sub_self,add_zero] at u v
  have t : 0 < (1/2-c)*ell0 := mul_pos (sub_pos.mpr d) ell_pos
  filter_upwards [h.pos,u.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < (1/2-c)*ell0 by simpa using t)),
    v.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < (1/2-c)*ell0 by simpa using t))] with i b f s
  obtain ⟨g,k⟩ := (y i).wide (m i) (w i)
  constructor
  · apply distance b g
    convert f using 2
    unfold Data.powers j
    ring
  · apply distance b k
    convert s using 2
    unfold Data.powers j
    ring

theorem Tends.powers (h : Tends l y m) (w : ι → ℝ) :
    Near l (fun i => (y i).powers (m i) (w i)) m :=
  h.near fun i => (y i).which (m i) (w i)

end
end EPI.Mixed
