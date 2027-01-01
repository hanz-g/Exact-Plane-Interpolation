import EPI.RotationEnds

/-! One rational perturbation and one homogeneous lift give both ordinary Taylor ranks on the normalization. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
namespace Problem

variable {r : Problem} {t : ℝ}

theorem Near.select (w : r.Near t) (g : r.Free t) :
    ∃ μ : ℤ, (μ=0 ∨ μ=1) ∧ (w.family μ).Simultaneous := by
  have take_phase (v : ℤ) (h : v=0 ∨ v=1)
      (p : w.profile.Fewer (r.small t+(v:ℝ)/2)) :
      ∃ μ : ℤ, (μ=0 ∨ μ=1) ∧ (w.family μ).Simultaneous := by
    obtain ⟨μ,a,y⟩ := w.realize v h
    have u := w.coherent g μ
    refine ⟨μ,a,u,u.interlaced ?_ ?_⟩
    · apply w.ends (β:=(w.family μ).β) _ (Int.fract_lt_one _)
      rw [y]
      rcases h with rfl|rfl <;> norm_num
    rwa [y]
  rcases w.profile.lower w.small_range.1 w.small_range.2 with h|h
  · exact take_phase 0 (Or.inl rfl) (by simpa using h)
  exact take_phase 1 (Or.inr rfl) (by simpa using h)

/-- The speed and both pole lifts are fixed before choosing the field or
the three finite ends. -/
structure Choice (r : Problem) where
  t : ℚ
  μ : ℤ
  near : r.Near t
  free : r.Free t
  parity : μ=0 ∨ μ=1
  interlace : (near.family μ).Simultaneous

theorem Narrow.simultaneous (u : r.Narrow) {η : ℝ} (p : 0 < η) :
    ∃ c : r.Choice, r.base < (c.t:ℝ) ∧ (c.t:ℝ) < r.base+η := by
  obtain ⟨t,w,g,b,v⟩ := u.rational p
  obtain ⟨μ,a,j⟩ := w.select g
  exact ⟨⟨t,μ,w,g,a,j⟩,b,v⟩

def Choice.f (c : r.Choice) := c.near.family c.μ
def Choice.s (c : r.Choice) := c.t-r.z*c.t^2

theorem Choice.slope (c : r.Choice) : (c.s:ℝ) = c.f.u.σ := by
  change ((c.t-r.z*c.t^2:ℚ):ℝ) = r.σ c.t
  unfold σ
  push_cast
  rfl

theorem Choice.tests (c : r.Choice) {K : Type*} [Field K] [CharZero K] {b : Fin 3 → K}
    (v : ∀ i, b i ≠ 0) :
    Function.Injective (c.f.jets b r.e) ∧ Function.Surjective (c.f.jets b (r.e+1)) :=
  c.interlace.tests v

end Problem

end
end EPI.Moment.Rotation
