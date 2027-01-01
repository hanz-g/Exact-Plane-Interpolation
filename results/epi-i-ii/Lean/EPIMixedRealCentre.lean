import EPIMixedLeadingConstants

/-! Solve the zero-deficit problem with K·T = 0, using only three intersections. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail Filter Topology

structure Data where
  k : ℤ
  e : ℤ
  x : ℤ

def Data.bar (y : Data) (m : ℝ) : ℝ := 12*(y.k/m)-11*(y.x/m)-y.e/m

def Data.disc (y : Data) (m : ℝ) : ℝ :=
  (y.bar m)^2 + 152*(y.k/m)*(2*(y.x/m)+m⁻¹-y.k/m)

def Data.root (y : Data) (m : ℝ) := (y.bar m - Real.sqrt (y.disc m))/152
def Data.left (y : Data) (m : ℝ) := y.root m * m
def Data.right (y : Data) (m : ℝ) := (y.k:ℝ) - 11*y.left m

def Data.change (y : Data) (a b : ℝ) :=
  (a*(11-9*a-2*y.e)+b*(2*a+2*y.x+1-b))/2

theorem Data.zero (y : Data) {m : ℝ} (hm : 0 < m) (hd : 0 ≤ y.disc m) :
    y.change (y.left m) (y.right m) = 0 := by
  have u : y.bar m * m = 12*y.k-11*y.x-(y.e:ℝ) := by
    unfold bar
    field_simp
  have w : (Real.sqrt (y.disc m)*m)^2 = (y.bar m*m)^2 +
      152*y.k*(2*y.x+1-(y.k:ℝ)) := by
    rw [mul_pow,Real.sq_sqrt hd,mul_pow]
    unfold disc
    field_simp
  unfold right left root change
  rw [u] at w
  rw [div_mul_eq_mul_div,sub_mul,u]
  linear_combination (-1/304)*w

structure Tends {ι : Type*} (l : Filter ι) (y : ι → Data) (m : ι → ℝ) : Prop where
  grows : Tendsto m l atTop
  k : Tendsto (fun i => (y i).k / m i) l (𝓝 K₀)
  e : Tendsto (fun i => (y i).e / m i) l (𝓝 E₀)
  x : Tendsto (fun i => (y i).x / m i) l (𝓝 X₀)

variable {ι : Type*} {l : Filter ι} {y : ι → Data} {m : ι → ℝ}

theorem Tends.pos (h : Tends l y m) : ∀ᶠ i in l, 0 < m i :=
  h.grows.eventually (eventually_gt_atTop 0)

theorem Tends.inv (h : Tends l y m) : Tendsto (fun i => (m i)⁻¹) l (𝓝 0) :=
  tendsto_inv_atTop_zero.comp h.grows

theorem Tends.bar (h : Tends l y m) :
    Tendsto (fun i => (y i).bar (m i)) l (𝓝 B₀) :=
  ((h.k.const_mul 12).sub (h.x.const_mul 11)).sub h.e

theorem Tends.disc (h : Tends l y m) :
    Tendsto (fun i => (y i).disc (m i)) l (𝓝 ((19*ell0)^2)) := by
  rw [← radicand]
  have x := ((h.x.const_mul 2).add h.inv).sub h.k
  rw [add_zero] at x
  exact (h.bar.pow 2).add ((h.k.const_mul 152).mul x)

theorem Tends.left (h : Tends l y m) :
    Tendsto (fun i => (y i).left (m i) / m i) l (𝓝 α) := by
  have z := (h.bar.sub h.disc.sqrt).div_const 152
  rw [Real.sqrt_sq (show 0 ≤ 19*ell0 by linarith [ell_pos]),
    show (B₀-19*ell0)/152 = α by linarith [leading.2.2.2]] at z
  apply z.congr'
  filter_upwards [h.pos] with i hi
  exact (mul_div_cancel_right₀ ((y i).root (m i)) hi.ne').symm

theorem Tends.right (h : Tends l y m) :
    Tendsto (fun i => (y i).right (m i) / m i) l (𝓝 β) := by
  have z := h.k.sub (h.left.const_mul 11)
  rw [show K₀-11*α = β by linarith [leading.1]] at z
  simpa only [Data.right,sub_div,mul_div_assoc] using z

end
end EPI.Mixed
