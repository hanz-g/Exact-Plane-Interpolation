import EPIPaperIIChordCaps
import BiranIIRenamePlane

/-! Transport at a given mass and relabeling of spherical caps. -/

namespace BiranII.Chord
noncomputable section
set_option autoImplicit false
open Finset
variable {α ι : Type*} [Fintype α] [Fintype ι]
variable {K : Type*} [Field K] [CharZero K]

section
/-! A sharper lower bound for the mass of the inserted block. -/
theorem small_rotation {x a X A h : ℝ} (hx : x^2+X^2 = 1) (ha : a^2+A^2 = 1)
    (hp : 0 ≤ a) (hA : 0 ≤ A) (hh : 0 ≤ h) (hs : h^2 ≤ 2)
    (hd : (x-a)^2+(X-A)^2 ≤ h^2) : a*(1-h^2/2)-A*h ≤ x := by
  have hu : 1-h^2/2 ≤ x*a+X*A := by linarith
  have he : (x*a+X*A)^2 + (X*a-x*A)^2 = 1 := by
    calc
      _ = (x^2+X^2)*(a^2+A^2) := by ring
      _ = 1 := by rw [hx,ha,one_mul]
  have hv : X*a-x*A ≤ h := by
    apply le_of_sq_le_sq _ hh
    have hl := pow_le_pow_left₀ (show 0 ≤ 1-h^2/2 by linarith) hu 2
    linarith [sq_nonneg (h^2/2)]
  have hm := congrArg (fun y => x*y) ha
  linarith [mul_le_mul_of_nonneg_left hu hp,mul_le_mul_of_nonneg_left hv hA]

theorem weight {u w : α ⊕ Unit → ℝ} (hu : radius u = 1) (hw : w ∈ positiveSphere _)
    {h : ℝ} (hs : h^2 ≤ 2) (hd : radius (u-w) ≤ h) :
    w (.inr ())*(1-h^2/2)-radius (headBlock w)*h ≤ u (.inr ()) := by
  refine small_rotation (X := radius (headBlock u)) ?_ ?_ (hw.1 _).le (radius_nonneg _)
    ((radius_nonneg _).trans hd) hs ?_
  · have e := outer_radius u; rw [hu] at e; linarith
  · have e := outer_radius w; rw [hw.2] at e; linarith
  have hg := pow_le_pow_left₀ (radius_nonneg _) hd 2
  rw [outer_radius,Pi.sub_apply] at hg
  have hi := pow_le_pow_left₀ (abs_nonneg _) (radius_sub (headBlock u) (headBlock w)) 2
  rw [sq_abs] at hi
  change (radius (headBlock u)-radius (headBlock w))^2 ≤ radius (headBlock (u-w))^2 at hi
  linarith
end

section
/-! Cap transport using the actual mass of the chosen component. -/
variable [Nonempty ι] {w : α ⊕ Unit → ℝ} {b : ι → ℝ} {M N h r t a : ℝ}

theorem transport_at (hw : w ∈ positiveSphere _) (hb : b ∈ positiveSphere _)
    (hx : exactThroughout K (cap w r) M) (hy : exactThroughout K (cap b t) N)
    (hs : sineSq h ≤ w (.inr ())^2*sineSq t) (hh : h^2 ≤ 2) (ht : 0 ≤ t)
    (ha : a ≤ w (.inr ())*(1-h^2/2)-radius (headBlock w)*h) (hp : 0 < a) (hr : h < r)
    {B : ℝ} (hX : M+1 ≤ B) (hY : N ≤ a*B) (he : seamError ι ≤ B*(r-h)) :
    exactThroughout K (cap (insertBlock w b) h) B := by
  have f := fun z (hz : z ∈ cap (insertBlock w b) h) =>
    projections (r := r) hw hb hs hh ht (le_refl _) hz
  have hw' : ∀ z ∈ cap (insertBlock w b) h, a ≤ collapse z (.inr ()) := by
    intro z hz
    exact ha.trans (weight (positive_collapse hz.1).2 hw hh
      ((outer_le (hw.1 _).le hb.2 hz.1.1).trans hz.2))
  apply weaken (projected hp (sub_pos.mpr hr) hx hy hw' (fun z hz => (f z hz).2.1)
    (fun z hz => (f z hz).2.2)) _ le_rfl
  exact max_le ((div_le_iff₀ hp).mpr ((mul_comm a B) ▸ hY))
    (max_le hX ((div_le_iff₀ (sub_pos.mpr hr)).mpr he))

omit [Nonempty ι] in
theorem relabel (e : α ≃ ι) {v : ι → ℝ} (hv : exactThroughout K (cap v t) N) :
    exactThroughout K (cap (v ∘ e) t) N := by
  intro n hn hN h d
  have he : realOrders (n ∘ e.symm) = realOrders n ∘ e.symm := rfl
  have ho : N ≤ radius (realOrders (n ∘ e.symm)) := by
    rw [he,rename_radius]
    exact hN
  have g : unitOrder (realOrders (n ∘ e.symm)) ∈ cap v t := by
    rw [he,rename_unit]
    refine ⟨rename_sphere _ h.1,?_⟩
    have hd : unitOrder (realOrders n) ∘ e.symm - v =
        (unitOrder (realOrders n)-v ∘ e) ∘ e.symm := by
      funext i
      simp
    rw [hd,rename_radius]
    exact h.2
  have h' := rename_exact e (n ∘ e.symm) (hv (n ∘ e.symm) (fun _ => hn _) ho g d)
  rwa [Function.comp_assoc,e.symm_comp_self,Function.comp_id] at h'
end

end
end BiranII.Chord
