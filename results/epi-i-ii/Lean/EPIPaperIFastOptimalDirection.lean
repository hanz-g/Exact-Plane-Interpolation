import EPIPaperIFastThreeDrop
import EPIWeightedBinarySharp

/-! Both fast filtrations of §6.1 recover precisely the direction along 3P. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Normal
variable {K : Type*} [Field K]

open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)

open PowerSeries Module
variable {D : Coble.Div} {A : Powers} {z : ℚ}

open EPI.Incidence.Coble.SmoothingWithArcs
variable {n o j : ℕ} {a b c d : PowerSeries K}

theorem fast_stabilizer [CharZero K] (t : FastData D A z)
    (e : n+o=A.a.toNat) (r : o ≤ 1) (u : IsUnit (a*d-b*c)) :
    Preserves n (fastRows A z o) a b c d ↔ PowerSeries.X^3 ∣ b := by
  have ha := fast_power t
  have w : 2.37 ≤ (A.b:ℝ)/A.a := t.window.1
  have hp : (0:ℝ) < A.a := by exact_mod_cast (show 0 < A.a by omega)
  have hb : 7 ≤ A.b := by
    have := (le_div_iff₀ hp).mp w
    have : (8:ℝ) ≤ A.a := by exact_mod_cast ha
    exact_mod_cast (by linarith : (7:ℝ) ≤ A.b)
  have h := fast_steps t.contact n o
  have i : 2-o < n := by omega
  have j : 2-o+1 = 3-o := by omega
  obtain ⟨hm,hl⟩ := drop_row t o r
  have l := h n le_rfl (3-o) (by omega)
  have k := h (2-o) i.le 0 (Nat.zero_le _)
  rw [Nat.sub_eq_zero_of_le (by omega : 3-o ≤ n),Nat.cast_zero,mul_zero,add_zero] at l
  rw [Nat.zero_sub,Nat.cast_zero,mul_zero,add_zero] at k
  apply h.sharp u (by decide) _ i
  · rw [j,hm,hl]; omega
  omega

theorem both_fast_stabilizers [CharZero K] (t : FastData D A z)
    (u : IsUnit (a*d-b*c)) :
    (Preserves A.a.toNat (fastRows A z 0) a b c d ↔ PowerSeries.X^3 ∣ b) ∧
    (Preserves (A.a.toNat-1) (fastRows A z 1) a b c d ↔ PowerSeries.X^3 ∣ b) := by
  have := fast_power t
  exact ⟨fast_stabilizer t (by omega) (by decide) u,
    fast_stabilizer t (by omega) (by decide) u⟩

end
end EPI.Elliptic
