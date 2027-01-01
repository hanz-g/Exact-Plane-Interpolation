import EPI.RotationInterlace

/-! Three exact floor identities for the common ordinary jet criterion, with the endpoint convention for a zero jet length. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

theorem two_floors (x : ℝ) : ⌊x⌋+⌊x-1/2⌋ = ⌊2*x⌋-1 := by
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  rcases lt_or_ge x ((⌊x⌋:ℝ)+1/2) with v|v
  · have t : ⌊x-1/2⌋ = ⌊x⌋-1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have s : ⌊2*x⌋ = 2*⌊x⌋ := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    omega
  have t : ⌊x-1/2⌋ = ⌊x⌋ := by rw [Int.floor_eq_iff]; constructor <;> linarith
  have s : ⌊2*x⌋ = 2*⌊x⌋+1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  omega

theorem half_spacing (x y : ℝ) {k : ℤ} (h : 2*y = (k:ℝ)+1/2) :
    ⌊y+x/2⌋+⌊-y+x/2⌋ = ⌊x+1/2⌋-1 := by
  rw [show -y+x/2 = y+x/2-1/2-k by linarith,Int.floor_sub_intCast,
    show x+1/2 = 2*(y+x/2)-k by linarith,Int.floor_sub_intCast]
  have := two_floors (y+x/2)
  omega

theorem complementary_floors {a b : ℝ} {k : ℤ} (s : a+b=k) (p : 0 < Int.fract b) :
    ⌊a⌋+⌊b⌋ = k-1 := by
  have y := Int.lt_floor_add_one b
  unfold Int.fract at p
  have t : ⌊a⌋ = k-1-⌊b⌋ := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  omega

theorem floor_compare (b i : ℤ) (x : ℝ) :
    (((b-⌊x⌋).toNat:ℕ):ℤ) ≤ i ↔ 0 ≤ (i:ℝ) ∧ (b:ℝ)-x ≤ i := by
  have e : (b:ℝ)-x ≤ i ↔ b-i ≤ ⌊x⌋ := by
    rw [Int.le_floor,Int.cast_sub]
    exact sub_le_comm
  rw [e]
  have f : (0:ℝ) ≤ i ↔ 0 ≤ i := by exact_mod_cast (Iff.rfl : 0 ≤ i ↔ 0 ≤ i)
  rw [f]
  omega

end
end EPI.Moment.Rotation
