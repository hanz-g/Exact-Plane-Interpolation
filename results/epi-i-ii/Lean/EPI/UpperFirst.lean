import EPI.UpperLayers
import EPI.UpperConstants

/-! The first trace has degree six times the sextic remainder. Handle
it separately, since its ten comparisons can be dependent. -/
namespace EPI.Roster.Upper
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
open Matrix Module LinearMap

open EPI.Roster.Five
variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]

theorem first_constants {w : ℕ} (hw : w ≤ 5) :
    finrank K (Space (coords K) (prefactor (coords K) (phi (coords K)) 0 w)
      (scale (coords K)) (6*w) 0 0 0) ≤ (w+1)*(w+2)/2 := by
  have b := system_dim_le K (6*w) 0 0 0 w
  rw [system,solution_dimension (coords_separated K),show (6*w+1)*(0+1) = 6*w+1 by omega] at b
  exact b.trans (Initial.upper hw)

variable {K}

omit [IsAlgClosed K] in
theorem weights_initial {A : Contact → K} (reg : Regular A)
    (Φ : Contact → K) (U w : ℕ) :
    weights A (prefactor A Φ U w) U = prefactor A Φ 0 w := by
  funext e
  rw [weights,prefactor,prefactor,zpow_zero,one_mul,zpow_natCast,mul_inv,
    ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (reg.den_ne _)),one_mul]

variable (K)

theorem first_range {H P U w : ℕ} (hw : w ≤ 5) (size : H+2*P = 20*U+6*w) (L : ℕ) :
    finrank K (LinearMap.range (restriction (coords K)
      (prefactor (coords K) (phi (coords K)) U w) (scale (coords K)) H P U L)) ≤
      (w+1)*(w+2)/2 := by
  have b := trace_bound (coords_regular K)
    (prefactor (coords K) (phi (coords K)) U w) (scale (coords K)) size L
  rw [weights_initial (coords_regular K)] at b
  exact b.trans (first_constants K hw)

theorem scale_nonzero (e : Contact) : scale (coords K) e ≠ 0 :=
  pow_ne_zero _ (div_ne_zero ((coords_regular K).den_ne e) ((coords_regular K).slope_ne e))

theorem pref_nonzero (U w : ℕ) (e : Contact) :
    prefactor (coords K) (phi (coords K)) U w e ≠ 0 :=
  inv_ne_zero (mul_ne_zero (zpow_ne_zero _ ((coords_regular K).den_ne e))
    (pow_ne_zero _ (phi_unit K e)))

/-- Retain the first trace contribution explicitly, to avoid subtracting
a larger natural number in a low degree. -/
theorem first_bound {H P U w : ℕ} (hw : w ≤ 5) (u : 0 < U) (size : H+2*P = 20*U+6*w)
    (height : 2*((U+1)/2) ≤ H) (width : 19+(U+1)/2 ≤ P) :
    finrank K (system (coords K) (phi (coords K)) H P U (limit H U) w) +
      cost H U + 6*w ≤ (H+1)*(P+1) + 9 + (w+1)*(w+2)/2 := by
  let _ : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  obtain ⟨h,rfl⟩ : ∃ h, H = h+2 := ⟨H-2,by omega⟩
  obtain ⟨p,rfl⟩ : ∃ p, P = p+1 := ⟨P-1,by omega⟩
  let A := coords K
  let B := prefactor A (phi A) U w
  let D := scale A
  have reg := coords_regular K
  let L := limit h (U-2)
  have a := layers (U:=U-2) (H:=h) (P:=p) reg
    (next_ne reg (pref_nonzero K U w) (scale_nonzero K)) (scale_nonzero K)
    (by omega) (by omega) (by omega)
  have b := first_range K hw size (L+1)
  have c := step reg B D h p U L
  rw [system,solution_dimension reg.sep,Int.toNat_natCast,limit_step u height,cost_step u]
  have e : (h+2+1)*(p+1+1) = (h+1)*(p+1) + h+2+2*(p+1)+1 := by ring
  dsimp only [A,B,D,L,Space] at a b c ⊢
  omega

end
end EPI.Roster.Upper
