import EPI.PolarRegular

/-! A rational family with a regular remainder and a square block of
strictly singular rank-one terms. The regular factors need only be invertible
at zero. The pole orders may coincide. -/
namespace EPI.Polar
open Matrix Module LinearMap
noncomputable section
set_option autoImplicit false

variable {J : Type*} [Fintype J] [DecidableEq J]

open Filter
variable {K : Type*} [Field K]
    {A B D H : K → Matrix J J K}

omit [Fintype J] [DecidableEq J] in
theorem regular_blocks (a : Entries A) (b : Entries B) (d : Entries D) (r : Entries H) :
    Entries (fun t => fromBlocks (A t) (H t) (-(D t)) (B t)) := by
  rintro (i|i) (j|j)
  · exact a i j
  · exact r i j
  · exact (d i j).neg
  exact b i j

def drops (K : Type*) [Field K] (w : J → ℕ) (t : K) :=
  diagonal (fun i => t^(w i))

def divide (w : J → ℕ) (B : K → Matrix J J K) (t : K) :=
  Matrix.of fun i j => (t^(w i))⁻¹ * B t i j

omit [Fintype J] in
theorem regular_drops (K : Type*) [Field K] (w : J → ℕ) : Entries (drops K w) := by
  intro i j
  by_cases e : i = j
  · subst j;simpa [drops] using (param K).pow (w i)
  simpa [drops,diagonal_apply_ne _ e] using regular_const (0:K)

omit [Fintype J] in
theorem vanish (K : Type*) [Field K] {w : J → ℕ} (pos : ∀ i, 0 < w i) :
    drops K w 0 = 0 := by
  unfold drops
  have e : (fun i => (0:K)^(w i)) = 0 := funext fun i => zero_pow (pos i).ne'
  rw [e];exact diagonal_zero

theorem cancel (w : J → ℕ) {t : K} (ht : t ≠ 0) (B : K → Matrix J J K) :
    drops K w t * divide w B t = B t := by
  ext i j
  rw [drops,diagonal_mul,divide,of_apply,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ht),one_mul]

theorem pole_minor (a : Entries A) (b : Entries B) (r : Entries H)
    (u : (A 0).det ≠ 0) (v : (B 0).det ≠ 0)
    {w : J → ℕ} (pos : ∀ i, 0 < w i) :
    ∀ᶠ t in cofinite, (A t * divide w B t + H t).det ≠ 0 := by
  have e := (regular_blocks a b (regular_drops K w) r).det
  have y : (fromBlocks (A 0) (H 0) (-(drops K w 0)) (B 0)).det ≠ 0 := by
    rw [vanish K pos,neg_zero,det_fromBlocks_zero₂₁]
    exact mul_ne_zero u v
  have nz : ∀ᶠ t : K in cofinite, t ≠ 0 := (Set.finite_singleton 0).compl_mem_cofinite
  filter_upwards [e.nonzero y,nz] with t ht nt
  exact graph_minor ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht))
    (cancel w nt B)

end
end EPI.Polar
