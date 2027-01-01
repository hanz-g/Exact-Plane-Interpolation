import EPIMixedScaleBounds

/-! The first variation depends asymptotically only on the rounded linear combination. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail Filter Topology

def Data.first (y : Data) (m : ℝ) (j : Bool) :=
  (11/2)*m⁻¹-y.e/m-(9/2)*((y.pick m j).a / m + y.left m / m)+(y.pick m j).b / m

def Data.second (y : Data) (m : ℝ) (j : Bool) :=
  (1/2)*m⁻¹+y.x/m-((y.pick m j).b / m + y.right m / m)/2+y.left m / m

def Data.deficit (y : Data) (P : Powers) : ℝ := y.change P.a P.b

theorem Data.increment (y : Data) {m : ℝ} (j : Bool) (hm : 0 < m) (hd : 0 ≤ y.disc m) :
    y.deficit (y.pick m j)/m - y.offset m j * ell0 =
      y.da m j * (y.first m j - (-14*ell0)) +
      y.db m j * (y.second m j - (-3*ell0)) := by
  rw [← y.offset_eq]
  have t := congrArg (fun z => z/m) (y.zero hm hd)
  unfold deficit first second da db
  simp only [change,zero_div] at t ⊢
  linear_combination t

variable {ι : Type*} {l : Filter ι} {y : ι → Data} {m : ι → ℝ}

theorem Tends.first (h : Tends l y m) (j : ι → Bool) :
    Tendsto (fun i => (y i).first (m i) (j i)) l (𝓝 (-14*ell0)) := by
  have a := h.near j
  have t := (((h.inv.const_mul (11/2)).sub h.e).sub
    ((a.a.add h.left).const_mul (9/2))).add a.b
  rwa [show 11/2*0-E₀-9/2*(α+α)+β = -14*ell0 by linarith [leading.2.1]] at t

theorem Tends.second (h : Tends l y m) (j : ι → Bool) :
    Tendsto (fun i => (y i).second (m i) (j i)) l (𝓝 (-3*ell0)) := by
  have a := h.near j
  have t := (((h.inv.const_mul (1/2)).add h.x).sub
    ((a.b.add h.right).div_const 2)).add h.left
  rwa [show 1/2*0+X₀-(β+β)/2+α = -3*ell0 by linarith [leading.2.2.1]] at t

theorem Tends.change (h : Tends l y m) (j : ι → Bool) :
    Tendsto (fun i => (y i).deficit ((y i).pick (m i) (j i))/m i -
      (y i).offset (m i) (j i) * ell0) l (𝓝 0) := by
  have f := (h.first j).sub_const (-14*ell0)
  have s := (h.second j).sub_const (-3*ell0)
  rw [sub_self] at f s
  have a := bounded_times_zero (f:=fun i => (y i).da (m i) (j i))
    (fun i => ((y i).bounded (m i) (j i)).1) f
  have b := bounded_times_zero (f:=fun i => (y i).db (m i) (j i))
    (fun i => ((y i).bounded (m i) (j i)).2) s
  have d := a.add b
  rw [zero_add] at d
  apply d.congr'
  have k : 0 < (19*ell0)^2 := by have := ell_pos; positivity
  filter_upwards [h.pos,h.disc.eventually (lt_mem_nhds k)] with i p t
  exact ((y i).increment (j i) p (le_of_lt t)).symm

end
end EPI.Mixed
