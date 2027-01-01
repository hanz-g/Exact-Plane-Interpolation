import EPI.RotationQuota

/-! Specialize to the literal homogeneous long character, scalar degree and rational speed from I §§11–12. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
open EPI.Tail EPI.Tail.Middle

variable {d m : ℤ} {a b : ℕ} {z : ℚ} {L : ℝ}

def homogeneous (d m : ℤ) (a b : ℕ) (z : ℚ) : Problem :=
  ⟨a,b,Tail.e d m,m%2,z⟩

theorem narrow (h : Parameters d m a b z) (w : Speed d m a b L z) :
    (homogeneous d m a b z).Narrow := by
  have hs : 2 ≤ a := by exact_mod_cast h.fastPow
  have he : 2 ∣ a := by exact_mod_cast h.even
  have x : (homogeneous d m a b z).base = τ a b := by
    simp [homogeneous,Problem.base,τ]
  have y : (homogeneous d m a b z).σ (homogeneous d m a b z).base = σ a b z := by
    rw [x]
    rfl
  have l : (homogeneous d m a b z).δ (homogeneous d m a b z).base = Δ d m a b z := by
    rw [Problem.δ,y,x,Problem.n,σ,Δ]
    simp only [homogeneous,Nat.cast_sub (show 1 ≤ a by omega),Nat.cast_one,Int.cast_natCast]
    ring
  refine ⟨hs,he,h.range.1,?_,?_,?_⟩
  · rw [x]
    constructor <;> linarith only [w.ratio.1,w.ratio.2]
  · rw [y]
    constructor <;> linarith only [w.gap.1,w.gap.2]
  rw [l]
  have q := target_bounds d m a b L
  constructor <;> linarith only [q.1,q.2,w.loss.1,w.loss.2]

variable (c : (homogeneous d m a b z).Choice)

theorem length_sum (h : Parameters d m a b z) :
    ∑ i ∈ range a, (c.f.q i:ℤ) = floorSum b z := by
  have g := reduced_admissible h
  have t := reduced_speed (show 0 < (z:ℝ) by linarith only [h.range.1])
  have w : c.f.T = 1/(speed z.num.natAbs z.den:ℝ) := by
    rw [t,Problem.Choice.f,c.near.family_T]
    rfl
  have u := Family.quota_sum (r:=c.f) g w
  rw [t] at u
  exact u

theorem index (h : Parameters d m a b z) :
    c.f.index = -fast d m a (floorSum b z) := by
  have p := c.interlace.1.index_double
  change 2*c.f.index = (a:ℤ)*(2*Tail.e d m+9*a-11)-2*∑ i ∈ range a, (c.f.q i:ℤ) at p
  rw [length_sum c h] at p
  linarith only [p,fast_double d m a (floorSum b z)]

/-- The same polynomial map, poles, and local parameters are used in the
two degrees. The codimension is the original floor-sum defect. -/
theorem normalized (h : Parameters d m a b z) {K : Type*} [Field K] [CharZero K]
    {x : Fin 3 → K} (v : ∀ i, x i ≠ 0) :
    Function.Injective (c.f.jets x (Tail.e d m)) ∧
    Function.Surjective (c.f.jets x (Tail.e d m+1)) ∧
    (Module.finrank K (LinearMap.ker (c.f.jets x (Tail.e d m+1))):ℤ) =
      a-fast d m a (floorSum b z) := by
  exact ⟨(c.tests v).1,(c.tests v).2,
    (c.interlace.kernel v).trans (by rw [sub_eq_add_neg,← index c h]; rfl)⟩

end
end EPI.Moment.Rotation
