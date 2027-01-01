import EPIPaperIIUpperTailNecessary
import Mathlib.Tactic.FieldSimp

/-! The optimal universal constant divided by D squared tends to its global infimum. -/

namespace BiranII.UpperTail
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {x w m : ι → ℝ} {C L D a t : ℝ}

section
/-! Transfer an interpolation estimate at arbitrary initial distortion X by using an intermediate weight. -/
variable {X Y : ℝ}

theorem refine_ratio (test : criterion ι X C) (hx : 1 ≤ X) (hy : 1 ≤ Y) (hc : 0 < C) :
    criterion ι (X*Y) (C*Y^2+C*(1+4*C*Y)) := by
  intro w hw hp n hl hu
  let v (i : ι) := max (w i) ((n i:ℝ)/X)
  have hx' : 0 < X := by linarith
  have hwv (i) : w i ≤ v i := le_max_left _ _
  have hv (i) : 0 < v i := (hw i).trans_le (hwv i)
  have hvn (i) : v i ≤ (n i:ℝ) := by
    refine max_le (hl i) ((div_le_iff₀ hx').mpr ?_)
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hx
  have hvy (i) : v i ≤ Y*w i := by
    refine max_le (le_mul_of_one_le_left (hw i).le hy) ((div_le_iff₀ hx').mpr ?_)
    exact (hu i).trans_eq (by ring)
  refine test v hv (transfer_any hc hy hw hwv hvy hp) n hvn ?_
  intro i
  rw [mul_comm]
  exact (div_le_iff₀ hx').mp (le_max_right _ _)

def works (D L : ℝ) := ∀ (α : Type) [Fintype α], criterion α D L

theorem works_lower (hd : 1 ≤ D) (hc : works D C) :
    2*D^2+1 < C := necessary_quadratic hd (fun _ => hc _)

theorem works_pos (hd : 1 ≤ D) (hc : works D C) : 0 < C := by
  linarith only [works_lower hd hc,sq_nonneg D]

theorem widen (hx : 1 ≤ X) (hy : 1 ≤ Y) (hc : works X C) :
    works (X*Y) (C*Y^2+C*(1+4*C*Y)) :=
  fun _ _ => refine_ratio (hc _) hx hy (works_pos hx hc)

theorem universal_quadratic (hc : works 1 C) (hd : 1 ≤ D) :
    works D ((2*C+4*C^2)*D^2) :=
  fun _ _ => from_one (works_pos le_rfl hc) hd (hc _)
end

section
/-! The infimum of all admissible normalized constants bounds the optimal threshold from below. -/
def best (D : ℝ) := sInf {c : ℝ | works D c}

def candidates : Set ℝ := {z | ∃ X C : ℝ, 1 ≤ X ∧ works X C ∧ z = C/X^2}

def rate := sInf candidates

theorem candidates_nonempty (hc : works 1 C) : candidates.Nonempty :=
  ⟨C/1^2,1,C,le_rfl,hc,rfl⟩

theorem candidates_lower {a : ℝ} (ha : a ∈ candidates) : 2 ≤ a := by
  obtain ⟨X,c,hx,hw,rfl⟩ := ha
  have hp : 0 < X := by linarith
  rw [le_div_iff₀ (by positivity)]
  linarith only [works_lower hx hw]

theorem candidates_bdd : BddBelow candidates := ⟨2,fun _ => candidates_lower⟩

theorem rate_bounds (hc : works 1 C) : 2 ≤ rate ∧ rate ≤ C := by
  have hu : C ∈ candidates := ⟨1,C,le_rfl,hc,by simp⟩
  exact ⟨le_csInf (candidates_nonempty hc) (fun _ => candidates_lower),
    csInf_le candidates_bdd hu⟩

theorem best_le (hd : 1 ≤ D) (hc : works D C) : best D ≤ C := by
  have hl : BddBelow {c : ℝ | works D c} := ⟨0,fun _ h => (works_pos hd h).le⟩
  exact csInf_le hl hc

theorem best_lower (hc : works 1 C) (hd : 1 ≤ D) : 2*D^2+1 ≤ best D :=
  le_csInf ⟨_,universal_quadratic hc hd⟩ (fun _ h => (works_lower hd h).le)

theorem rate_le (hc : works 1 C) (hd : 1 ≤ D) : rate ≤ best D/D^2 := by
  have hp : 0 < D := by linarith
  rw [le_div_iff₀ (by positivity)]
  apply le_csInf ⟨_,universal_quadratic hc hd⟩
  intro c h
  exact (le_div_iff₀ (by positivity)).mp (csInf_le candidates_bdd ⟨D,c,hd,h,rfl⟩)

theorem rate_eq (hc : works 1 C) :
    rate = sInf {z : ℝ | ∃ D, 1 ≤ D ∧ z = best D / D^2} := by
  let S := {z : ℝ | ∃ D, 1 ≤ D ∧ z = best D / D^2}
  have hl (x) (hx : x ∈ S) : rate ≤ x := by
    obtain ⟨d,hd,rfl⟩ := hx
    exact rate_le hc hd
  have hn : S.Nonempty := ⟨_,1,le_rfl,rfl⟩
  refine le_antisymm (le_csInf hn hl) (le_csInf (candidates_nonempty hc) ?_)
  rintro x ⟨d,c,hd,he,rfl⟩
  have hb : BddBelow S := ⟨rate,hl⟩
  exact (csInf_le hb ⟨d,hd,rfl⟩).trans (div_le_div_of_nonneg_right (best_le hd he) (sq_nonneg d))
end

section
/-! The optimal universal threshold divided by the squared distortion converges to its global infimum. -/
open Filter Topology

theorem eventually_below {X b : ℝ} (hx : 1 ≤ X) (hw : works X C)
    (hb : C/X^2 < b) :
    ∀ᶠ D : ℝ in atTop, best D/D^2 < b := by
  have hp : 0 < X := by linarith
  have hc := works_pos hx hw
  have hz : 0 < b*X^2-C :=
    sub_pos.mpr ((div_lt_iff₀ (sq_pos_of_pos hp)).mp hb)
  let M := (C+4*C^2)/(b*X^2-C)
  apply eventually_atTop.mpr
  refine ⟨max 1 (M+1)*X,?_⟩
  intro D hd
  let Y := D/X
  have hY : max 1 (M+1) ≤ Y := (le_div_iff₀ hp).mpr hd
  have hy := (le_max_left _ _).trans hY
  have hM : M < Y := lt_of_lt_of_le (by linarith : M < M+1) ((le_max_right _ _).trans hY)
  have he : X*Y = D := mul_div_cancel₀ _ hp.ne'
  rw [← he]
  have hxy : 1 ≤ X*Y := one_le_mul_of_one_le_of_one_le hx hy
  rw [div_lt_iff₀ (sq_pos_of_pos (by linarith))]
  apply lt_of_le_of_lt (best_le hxy (widen hx hy hw))
  have h₁ := (div_lt_iff₀ hz).mp hM
  have h₂ := mul_lt_mul_of_pos_right h₁ (show 0 < Y by linarith)
  linarith only [h₂,mul_le_mul_of_nonneg_left hy hc.le]

theorem best_limit (hc : works 1 C) :
    Tendsto (fun D : ℝ => best D / D^2) atTop (𝓝 rate) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    exact (eventually_ge_atTop 1).mono (fun _ hd => ha.trans_le (rate_le hc hd))
  intro b hb
  obtain ⟨z,⟨X,c,hx,hw,rfl⟩,he⟩ := exists_lt_of_csInf_lt (candidates_nonempty hc) hb
  exact eventually_below hx hw he

theorem sharp_asymptotic (hc : works 1 C) :
    ∃ A : ℝ, 2 ≤ A ∧ A ≤ C ∧
      A = sInf {z : ℝ | ∃ D, 1 ≤ D ∧ z = best D / D^2} ∧
      Tendsto (fun D : ℝ => best D / D^2) atTop (𝓝 A) :=
  ⟨rate,(rate_bounds hc).1,(rate_bounds hc).2,rate_eq hc,best_limit hc⟩
end

end
end BiranII.UpperTail
