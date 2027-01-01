import EPI.RotationLower
import EPI.RotationUpper
import EPI.MomentInterlace
import EPI.MomentReverse

/-! Translate both real counts back to one sorted interlacing over the full signed integer axis. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment.Line

def below (a : ℕ) (R : ℕ → ℤ) (p : ℤ) : Finset ℤ :=
  (filter (fun i => R (a-1-i) ≤ p) (range a)).image (fun i : ℕ => (i:ℤ))

variable {a i : ℕ} {p j : ℤ} {R T : ℕ → ℤ}

theorem below_nat : (i:ℤ) ∈ below a R p ↔ i < a ∧ R (a-1-i) ≤ p := by
  simp [below]

theorem below_card (a : ℕ) (R : ℕ → ℤ) (p : ℤ) :
    #(below a R p)+above R 0 a (p+1) = a := by
  have t (k : ℕ) : (p+1 ≤ R (a-1-k)) ↔ ¬ R (a-1-k) ≤ p := by omega
  rw [below,card_image_of_injective _ (by intro i j e; exact Int.ofNat_injective e),← reflected R a (p+1),
    above,← range_eq_Ico]
  simp only [t,card_filter_add_card_filter_not,card_range]

theorem squeeze (h : ∀ p, #(below a T p) ≤ #(below a R p) ∧
    #(below a R p) ≤ #(below a T (p+1))) : Interlaces a R T := by
  apply (interlaces_iff (S:=fun i => T i-1) (fun _ _ => rfl)).mpr
  have z (p : ℤ) : above R 0 a p ≤ above T 0 a p ∧ above T 0 a (p+1) ≤ above R 0 a p := by
    have w := h (p-1)
    have x := below_card a T (p-1)
    have y := below_card a R (p-1)
    have t := below_card a T p
    rw [sub_add_cancel] at w x y
    omega
  refine ⟨fun p => (z p).1,fun p => ?_⟩
  have e : above (fun i => T i-1) 0 a p = above T 0 a (p+1) := by
    apply congrArg card
    exact filter_congr fun i _ => by dsimp; omega
  rw [e]
  exact (z p).2

namespace Profile

variable {u : Profile} {β : ℝ}

theorem interlace (e : u.Ends a β) (f : u.Fewer β)
    (g : ∀ p : ℤ, ∃ j : ℤ,
      ∀ i, i < a →
        (R (a-1-i) ≤ p ↔ (i:ℝ) < (j-β)/u.σ) ∧
        (T (a-1-i) ≤ p → u.hit (u.D-1) β (j-β) i) ∧
        (u.hit u.D β (j-β) i → T (a-1-i) ≤ p+1)) :
    Interlaces a R T := by
  apply squeeze
  intro p
  obtain ⟨j,t⟩ := g p
  have b : below a R p = initial a ((j-β)/u.σ) := by
    ext x
    rcases le_or_gt 0 x with v|v
    · lift x to ℕ using v
      rw [below_nat,prefix_iff,Int.cast_natCast]
      by_cases k : x < a
      · rw [(t x k).1]
        simp [k]
      omega
    simp only [below,mem_image,prefix_iff]
    constructor
    · rintro ⟨y,_,rfl⟩
      omega
    · intro w; omega
  rw [b]
  constructor
  · have z : ∀ i ∈ below a T p, u.hit (u.D-1) β (j-β) i := by
      rintro i h
      obtain ⟨x,v,rfl⟩ := mem_image.mp h
      exact (t x (mem_range.mp (mem_filter.mp v).1)).2.1 (mem_filter.mp v).2
    have w := f j _ z
    have n := prefix_card a ((j-β)/u.σ)
    have := below_card a T p
    omega
  apply upper e
  intro i h v x
  lift i to ℕ using h
  have k : i < a := by omega
  exact below_nat.mpr ⟨k,(t i k).2.2 x⟩

end Profile

end
end EPI.Moment.Rotation
