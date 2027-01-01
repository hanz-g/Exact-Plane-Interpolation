import EPIPaperIMovingIntersection
import Mathlib.RingTheory.PowerSeries.Basic

/-! Local frames at the moving point. In the frame of the transverse pair each occurrence of the moving zero contributes a power of the local parameter. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]


open BiranII
variable {H : Type*} [AddCommGroup H] [Module K H]
  {J : Type*} [AddCommGroup J] [Module K J] {k e a : ℕ}


open PowerSeries

def expansion (a : ℕ) (c : ℕ → W →ₗ[K] PowerSeries K) (t : K) (w : W) :=
  ∑ j ∈ Finset.range (a+1), t^j • (PowerSeries.X ^ (a-j) * c j w)

structure Frame (K W H : Type*) [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup H] [Module K H] (a : ℕ) where
  π : K → W →ₗ[K] H
  series : H →ₗ[K] PowerSeries K
  faithful : Function.Injective series
  entries : ℕ → W →ₗ[K] PowerSeries K
  expand : ∀ t w, series (π t w) = expansion a entries t w

theorem path_range (n : ℕ) (g : ℕ → K → V) (h : ∀ i, polyPath (g i)) :
    polyPath (fun t => ∑ i ∈ Finset.range n, g i t) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact path_const _
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact path_add ih (h n)

namespace Frame
variable (R : Frame K W H a)

theorem curve (w : W) : polyPath (fun t => R.π t w) := by
  obtain ⟨l,h⟩ := R.series.exists_leftInverse_of_injective (ker_eq_bot.mpr R.faithful)
  have e : polyPath (fun t => R.series (R.π t w)) := by
    simp only [R.expand,expansion]
    exact path_range _ (fun j t => t^j • (PowerSeries.X ^ (a-j) * R.entries j w))
      (fun _ => path_scale (path_const _) _)
  have g := path_map e l
  have s (u : H) : l (R.series u) = u := LinearMap.congr_fun h u
  simpa only [s] using g

def read (i : ℕ) : H →ₗ[K] K := (coeff i).comp R.series

def term (i j : ℕ) : W →ₗ[K] K :=
  (coeff i).comp ((LinearMap.mulLeft K (PowerSeries.X ^ (a-j))).comp (R.entries j))

theorem term_apply (i j : ℕ) (w : W) :
    R.term i j w = if a-j ≤ i then coeff (i-(a-j)) (R.entries j w) else 0 :=
  coeff_X_pow_mul' _ _ _

theorem sum_row (i : ℕ) (t : K) (w : W) :
    R.read i (R.π t w) = ∑ j ∈ Finset.range (a+1), t^j • R.term i j w := by
  change coeff i (R.series (R.π t w)) = _
  rw [R.expand,expansion,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => map_smul _ _ _)

end Frame

end
end EPI.MovingZero
