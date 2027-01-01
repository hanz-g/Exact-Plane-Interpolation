import EPI.UpperBase
import EPI.UpperLargeTrace

/-! All layers after the first have at least twenty trace coefficients.
Their independent comparisons, the opposite-point conditions and the
last fiber bound have the expected total codimension. -/
namespace EPI.Roster.Upper
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
open Matrix Module LinearMap

variable {K : Type*} [Field K] [CharZero K] {H P U L N : ℕ}
variable {A B D : Contact → K}

/-- The number of independent conditions including ten constant comparisons. -/
def cost (H U : ℕ) := 10*H + 5*U*(U+1) + 10

def limit (H U : ℕ) := H - (U+1)/2

theorem cost_step {H U : ℕ} (u : 0 < U) :
    cost (H+2) U = cost H (U-2) + 20*U + 10 := by
  unfold cost
  rcases U with _|_|k
  · omega
  · simp;omega
  rw [show k+1+1-2 = k by omega]
  ring

theorem limit_step {H U : ℕ} (u : 0 < U) (b : 2*((U+1)/2) ≤ H+2) :
    limit (H+2) U = limit H (U-2)+1 := by
  unfold limit
  omega

theorem weights_nonzero (reg : Regular A) (hb : ∀ e, B e ≠ 0) (U : ℕ) (e : Contact) :
    weights A B U e ≠ 0 := mul_ne_zero (pow_ne_zero _ (reg.den_ne _)) (hb _)

theorem large_range (reg : Regular A) (hb : ∀ e, B e ≠ 0) (D : Contact → K)
    (size : H+2*P = 20*U+N) (n : 19 ≤ N) (L : ℕ) :
    finrank K (LinearMap.range (restriction A B D H P U L)) + 10 ≤ N+1 :=
  (Nat.add_le_add_right (trace_bound reg B D size L) _).trans
    (trace_large reg (weights_nonzero reg hb U) D N n)

theorem layers (reg : Regular A) (hb : ∀ e, B e ≠ 0) (hd : ∀ e, D e ≠ 0)
    (size : 20*U+19 ≤ H+2*P) (height : 2*((U+1)/2) ≤ H) (width : 19+(U+1)/2 ≤ P) :
    finrank K (Space A B D H P U (limit H U)) + cost H U ≤ (H+1)*(P+1) := by
  let _ : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  induction U using Nat.strong_induction_on generalizing H P B with
  | ind U ih =>
    by_cases u : U = 0
    · subst U
      rw [show limit H 0 = H by unfold limit;omega,
        show cost H 0 = 10*(H+1) by unfold cost;ring]
      exact base_bound reg hb hd H P (by omega)
    obtain ⟨h,rfl⟩ : ∃ h, H = h+2 := ⟨H-2,by omega⟩
    obtain ⟨p,rfl⟩ : ∃ p, P = p+1 := ⟨P-1,by omega⟩
    have a := ih (U-2) (by omega) (H:=h) (P:=p) (next_ne reg hb hd)
      (by omega) (by omega) (by omega)
    let n := h+2+2*(p+1)-20*U
    have b := large_range (U:=U) (H:=h+2) (P:=p+1) (N:=n) reg hb D
      (by omega) (by omega) (limit h (U-2)+1)
    have c := step reg B D h p U (limit h (U-2))
    rw [limit_step (by omega) height,cost_step (by omega)]
    have e : (h+2+1)*(p+1+1) = (h+1)*(p+1) + h+2+2*(p+1)+1 := by ring
    omega

end
end EPI.Roster.Upper
