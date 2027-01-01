import EPIPaperIIChordSineBound
import EPIPaperIIChordCompactTransport

/-! Transport for closed caps and the nearest direction on an inner latitude. -/

namespace BiranII.Chord
noncomputable section
set_option autoImplicit false
open Finset
variable {α ι : Type*} [Fintype α] [Fintype ι]
variable {K : Type*} [Field K] [CharZero K]

section
/-! General closed caps, allowing the same choice of center on every order scale. -/
def cap (w : ι → ℝ) (r : ℝ) : Set (ι → ℝ) :=
  {v | v ∈ positiveSphere ι ∧ radius (v-w) ≤ r}

theorem tube {w z : ι → ℝ} {h r : ℝ}
    (he : radius (z-w) ≤ h) : holdsTube (cap w r) (r-h) z := by
  intro y hy hd
  refine ⟨hy,?_⟩
  have u := radius_triangle (y-z) (z-w)
  rw [sub_add_sub_cancel] at u
  have i : radius (z-y) = radius (y-z) := by
    apply (sq_eq_sq₀ (radius_nonneg _) (radius_nonneg _)).mp
    rw [radius_sq,radius_sq]
    exact sum_congr rfl fun _ _ => sub_sq_comm _ _
  linarith

variable [Nonempty ι] {w : α ⊕ Unit → ℝ} {b : ι → ℝ} {M N h r t a : ℝ}

theorem projections (hw : w ∈ positiveSphere _) (hb : b ∈ positiveSphere _)
    (hs : sineSq h ≤ w (.inr ())^2*sineSq t) (hh : h^2 ≤ 2) (ht : 0 ≤ t)
    (ha : a ≤ w (.inr ()) - h)
    {z : α ⊕ ι → ℝ} (hz : z ∈ cap (insertBlock w b) h) :
    a ≤ collapse z (.inr ()) ∧ holdsTube (cap w r) (r-h) (collapse z) ∧
      peelBlock z ∈ cap b t := by
  have hd := (outer_le (hw.1 _).le hb.2 hz.1.1).trans hz.2
  have hl := (abs_le.mp ((coord_bound _ (.inr ())).trans hd)).1
  rw [Pi.sub_apply] at hl
  exact ⟨by linarith,tube hd,normalize_positive (x := tailBlock z) (fun i => hz.1.1 (.inr i)),
      peel_le hz.1 hw hb.2 hh ht hs hz.2⟩

theorem fuse (hw : w ∈ positiveSphere _) (hb : b ∈ positiveSphere _)
    (hx : exactThroughout K (cap w r) M) (hy : exactThroughout K (cap b t) N)
    (hs : sineSq h ≤ w (.inr ())^2*sineSq t) (hh : h^2 ≤ 2) (ht : 0 ≤ t)
    (ha : a ≤ w (.inr ()) - h) (hp : 0 < a) (hr : h < r) :
    exactThroughout K (cap (insertBlock w b) h) (threshold ι M N a (r-h)) := by
  have f := fun z (hz : z ∈ cap (insertBlock w b) h) =>
    projections (r := r) hw hb hs hh ht ha hz
  exact projected hp (sub_pos.mpr hr) hx hy (fun z hz => (f z hz).1)
    (fun z hz => (f z hz).2.1) (fun z hz => (f z hz).2.2)

omit [CharZero K] [Nonempty ι] in
theorem weaken {w : ι → ℝ} (he : exactThroughout K (cap w r) M)
    (hl : M ≤ N) (hr : t ≤ r) : exactThroughout K (cap w t) N :=
  fun n hn hN hv => he n hn (hl.trans hN) ⟨hv.1,hv.2.trans hr⟩
end

section
/-! The nearest unit direction on a prescribed inner latitude realizes the sine bound. -/
theorem tangent {w : α ⊕ Unit → ℝ} {b v : ι → ℝ}
    (hw : w ∈ positiveSphere _) (hb : b ∈ positiveSphere _) (hv : v ∈ positiveSphere _)
    {t : ℝ} (ht : radius (v-b) = t) (hs : t^2 < 2) :
    ∃ u ∈ positiveSphere (α ⊕ Unit), ∀ y ∈ positiveSphere (α ⊕ Unit),
      radius (insertBlock u v - insertBlock w b) ≤ radius (insertBlock y v - insertBlock w b) ∧
      radius (insertBlock u v - insertBlock w b)^2 < 2 ∧
      sineSq (radius (insertBlock u v - insertBlock w b)) = w (.inr ())^2*sineSq t := by
  let p := shifted w (w (.inr ())*(1-t^2/2))
  have hp : ∀ i, 0 < p i := by
    rintro (i|i)
    · exact hw.1 (.inl i)
    exact mul_pos (hw.1 (.inr ())) (show 0 < 1-t^2/2 by linarith)
  have hm := radius_pos_one _ (hp (.inr ()))
  have hx := normalize_positive hp
  have hq : radius p ^ 2 = 1 - w (.inr ())^2*sineSq t := by
    have hr := outer_radius w
    rw [hw.2] at hr
    rw [outer_radius]
    change radius (headBlock w)^2 + (w (.inr ())*(1-t^2/2))^2 = _
    unfold sineSq
    linarith
  have he (z : α ⊕ Unit → ℝ) :
      radius (insertBlock z v - insertBlock w b)^2 =
        radius (z-p)^2 + w (.inr ())^2*sineSq t := by
    rw [inserted_diff hb.2 hv.2,ht]
    exact (sub_add_cancel _ _).symm.trans
      (congrArg (fun r => r + w (.inr ())^2*sineSq t) (foot z w t).symm)
  have hD : radius (unitOrder p - p) = |1-radius p| := by
    have g : unitOrder p - p = (1-radius p) • unitOrder p := by
      rw [sub_smul,one_smul,scale_unit_order p hm]
    rw [g,radius_smul,hx.2,mul_one]
  refine ⟨unitOrder p,hx,?_⟩
  intro y hy
  have hd : radius (insertBlock (unitOrder p) v - insertBlock w b)^2 = 2-2*radius p := by
    rw [he,hD,sq_abs]
    linarith
  refine ⟨?_,by linarith,?_⟩
  · apply le_of_sq_le_sq _ (radius_nonneg _)
    rw [he,he,hD]
    have g := radius_sub y p
    rw [hy.2] at g
    exact add_le_add_left (pow_le_pow_left₀ (abs_nonneg _) g 2) _
  · unfold sineSq
    rw [hd]
    unfold sineSq at hq
    linarith
end

end
end BiranII.Chord
