import EPIPaperIRayCritical

/-! The normalized chart is locally injective precisely where it has a smooth inverse. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pencil
variable (F : Pencil V) {p : V × ℝ} {u w : V} {a t : ℝ}

theorem normalized (h : p ∈ F.source) (k : F.J p.1 (F.line p.2) ≠ 0) :
    (F.SmoothLocal p ↔ F.J F.L p.1 ≠ 0) ∧ (F.OneToOne p ↔ F.J F.L p.1 ≠ 0) := by
  have b : F.OneToOne p → F.J F.L p.1 ≠ 0 := fun i e => F.critical h e k i
  exact ⟨⟨b ∘ F.injective_of_local,F.smooth_local h⟩,
    ⟨b,F.injective_of_local ∘ F.smooth_local h⟩⟩

end Pencil

structure Pair (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  J : V →L[ℝ] V →L[ℝ] ℝ
  sym : ∀ u v, J u v = J v u
  K : V
  C : V
  B : V
  canonical : J K K = -1
  slow : 0 < J K C
  fast : 0 < J K B

namespace Pair
variable (R : Pair V)

def k := R.J R.K R.C
def κ := R.J R.K R.B
def Z := R.κ⁻¹ • R.B
def L := R.C - (R.k/R.κ) • R.B
def rate (t : ℝ) := R.k + R.κ*t
def ratio (a : ℝ) := (1-R.k*a) / (R.κ*a)
def Y (t : ℝ) := R.C + t • R.B

theorem kpos : 0 < R.k := R.slow
theorem κpos : 0 < R.κ := R.fast

theorem rate_pos {t : ℝ} (h : 0 < t) : 0 < R.rate t :=
  add_pos R.kpos (mul_pos R.κpos h)

def pencil : Pencil V where
  J := R.J
  sym := R.sym
  K := R.K
  L := R.L
  Z := R.Z
  canonical := R.canonical
  perp := by
    rw [L,map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ R.k R.κpos.ne').symm
  unit := by
    rw [Z,map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ R.κpos.ne'

theorem dot (u : V) : R.J R.L u = R.J R.C u - R.k/R.κ * R.J R.B u := by
  rw [R.sym,L,map_sub,map_smul,smul_eq_mul,R.sym u R.C,R.sym u R.B]

theorem crit (u : V) :
    R.J R.L u ≠ 0 ↔ R.κ * R.J u R.C - R.k * R.J u R.B ≠ 0 := by
  rw [R.dot,R.sym R.C u,R.sym R.B u]
  have h := R.κpos.ne'
  have a : R.κ * R.J u R.C - R.k * R.J u R.B =
      R.κ * (R.J u R.C - R.k/R.κ * R.J u R.B) := by
    rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ h]
  rw [a,mul_ne_zero_iff]
  simp [h]

end Pair

end
end EPI.RayPair
