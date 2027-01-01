import EPI.BridgeDifferential

/-! Residual plane systems in the fast degeneration. The first point is free for r = 0 and simple for r = 1. Subtracting the sextic from either system releases the first point entirely. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


def layer (n r : ℕ) := systemClass (6*n+1) r (2*n-1)

theorem fast_layer : layer 11 23 = fast := rfl
theorem layer_nonneg (n r : ℕ) : 0 ≤ (layer n r).1 := Int.natCast_nonneg _
theorem positive_degree (n r : ℕ) : (J:Div).1 ≤ (layer (n+1) r).1 := by
  change (6:ℤ) ≤ ((6*(n+1)+1:ℕ):ℤ)
  omega

theorem peel_degree (n r : ℕ) : (layer (n+1) r - J).1 = (layer n 0).1 := by
  change ((6*(n+1)+1:ℕ):ℤ) - 6 = ((6*n+1:ℕ):ℤ)
  omega

theorem peel_orders (n : ℕ) (h : r ≤ 2) :
    ordersOf (layer (n+1) r - J) = ordersOf (layer n 0) := by
  funext i
  by_cases t : i = 0 <;> simp [layer,systemClass,ordersOf,J,t] <;> omega

theorem peel_sections (v : Ten → K × K) (n : ℕ) (h : r ≤ 2) :
    sections v (layer (n+1) r - J) = sections v (layer n 0) := by
  rw [sections,peel_degree,peel_orders n h,sections]

theorem peel_h0 (v : Ten → K × K) (n : ℕ) (h : r ≤ 2) :
    h0 v (layer (n+1) r - J) = h0 v (layer n 0) := by
  rw [h0_eq (by rw [peel_degree];exact layer_nonneg _ _),peel_sections v n h,h0_eq (layer_nonneg ..)]

theorem cost (n : ℕ) :
    2 + norm (layer n 0) - Kdot (layer n 0) = 2*((24:ℤ)*n+3) := by
  cases n with
  | zero => simp [layer,systemClass,norm_formula,k_formula]
  | succ n =>
    rw [norm_formula,k_formula]
    simp [layer,systemClass,Fin.sum_univ_succ,show 2*(n+1)-1=2*n+1 by omega]
    ring

theorem meet (n : ℕ) : pair (layer (n+1) 1) J = 22 := by
  simp [pair,layer,systemClass,J,Fin.sum_univ_succ,show 2*(n+1)-1=2*n+1 by omega]
  ring

theorem lower (v : Ten → K × K) (n : ℕ) : 24*n+3 ≤ h0 v (layer n 0) := by
  have y := signed_lower v (layer_nonneg n 0)
  rw [cost] at y
  rw [h0_eq (layer_nonneg ..)]
  omega

end
end EPI.Incidence.Coble.Seam
