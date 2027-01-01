import EPIPaperIIChordProjection

/-! Control both inverse projections with the exact squared sine of the inner angle. -/

namespace BiranII.Chord
noncomputable section
set_option autoImplicit false
open Finset
variable {α ι : Type*} [Fintype α] [Fintype ι]
variable {K : Type*} [Field K] [CharZero K]

section
/-! A squared-distance identity for gluing spherical directions. -/
variable {u w : α ⊕ Unit → ℝ} {b v : ι → ℝ}

theorem inserted_diff (hb : radius b = 1) (hv : radius v = 1) (u w : α ⊕ Unit → ℝ) :
    radius (insertBlock u v - insertBlock w b)^2 =
    radius (u-w)^2 + u (.inr ())*w (.inr ())*radius (v-b)^2 := by
  rw [split_radius,outer_radius (u-w)]
  have ht : tailBlock (insertBlock u v - insertBlock w b) =
      u (.inr ()) • v - w (.inr ()) • b := rfl
  have hh : headBlock (insertBlock u v - insertBlock w b) = headBlock (u-w) := rfl
  rw [ht,hh,polar hv hb,Pi.sub_apply,add_assoc]

variable [Nonempty ι] {z : α ⊕ ι → ℝ}

theorem peel_diff (hb : radius b = 1) (hz : ∀ i, 0 < z i) (w : α ⊕ Unit → ℝ) :
    radius (z-insertBlock w b)^2 =
      radius (collapse z-w)^2 + radius (tailBlock z)*w (.inr ())*radius (peelBlock z-b)^2 := by
  have he := inserted_diff hb (unit_order_norm _ (positive_tail hz)) (collapse z) w
  rw [← show peelBlock z = unitOrder (tailBlock z) from rfl,insert_peel hz] at he
  exact he

theorem outer_le (hw : 0 ≤ w (.inr ())) (hb : radius b = 1)
    (hz : ∀ i, 0 < z i) :
    radius (collapse z-w) ≤ radius (z-insertBlock w b) := by
  apply le_of_sq_le_sq _ (radius_nonneg _)
  rw [peel_diff hb hz]
  exact le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (radius_nonneg _) hw) (sq_nonneg _))
end

section
/-! Convert inner chordal radius to the exact squared sine at the insertion weight. -/
def sineSq (r : ℝ) := r^2 * (1-r^2/4)

theorem projected_radius {w : α ⊕ Unit → ℝ} (hw : radius w = 1)
    {h r : ℝ} (hh : h^2 ≤ 2) (hs : sineSq h ≤ w (.inr ())^2*sineSq r) :
    radius (shifted w (w (.inr ())*(1-r^2/2))) ≤ 1-h^2/2 := by
  apply le_of_sq_le_sq _ (by linarith)
  have he := outer_radius w
  rw [hw] at he
  rw [outer_radius]
  change radius (headBlock w)^2 + (w (.inr ())*(1-r^2/2))^2 ≤ _
  unfold sineSq at hs
  linarith

theorem foot (u w : α ⊕ Unit → ℝ) (r : ℝ) :
    radius (u-shifted w (w (.inr ())*(1-r^2/2)))^2 =
      radius (u-w)^2 + u (.inr ())*w (.inr ())*r^2 - w (.inr ())^2*sineSq r := by
  rw [outer_radius,outer_radius (u-w),Pi.sub_apply,Pi.sub_apply]
  change radius (headBlock (u-w))^2 + (u (.inr ())-w (.inr ())*(1-r^2/2))^2 = _
  unfold sineSq
  ring

theorem obstruction {u w : α ⊕ Unit → ℝ} (hu : radius u = 1) (hw : radius w = 1)
    {h r : ℝ} (hh : h^2 ≤ 2) (hs : sineSq h ≤ w (.inr ())^2*sineSq r) :
    h^2 ≤ radius (u-w)^2 + u (.inr ())*w (.inr ())*r^2 := by
  have ht := projected_radius hw hh hs
  have hd := (abs_le.mp (radius_sub u (shifted w (w (.inr ())*(1-r^2/2))))).2
  rw [hu] at hd
  have hg := pow_le_pow_left₀ (show 0 ≤ h^2/2 by positivity)
    (show h^2/2 ≤ radius (u-shifted w (w (.inr ())*(1-r^2/2))) by linarith) 2
  rw [foot] at hg
  unfold sineSq at hg hs
  linarith

theorem peel_le [Nonempty ι] {z : α ⊕ ι → ℝ} {w : α ⊕ Unit → ℝ} {b : ι → ℝ}
    (hz : z ∈ positiveSphere _) (hw : w ∈ positiveSphere _) (hb : radius b = 1)
    {h r : ℝ} (hh : h^2 ≤ 2) (hr : 0 ≤ r) (hs : sineSq h ≤ w (.inr ())^2*sineSq r)
    (hd : radius (z-insertBlock w b) ≤ h) : radius (peelBlock z-b) ≤ r := by
  have hi := pow_le_pow_left₀ (radius_nonneg _) hd 2
  rw [peel_diff hb hz.1] at hi
  have ho := obstruction (positive_collapse hz).2 hw.2 hh hs
  apply le_of_sq_le_sq _ hr
  exact le_of_mul_le_mul_left (le_of_add_le_add_left (hi.trans ho))
    (mul_pos (positive_tail hz.1) (hw.1 _))
end

end
end BiranII.Chord
