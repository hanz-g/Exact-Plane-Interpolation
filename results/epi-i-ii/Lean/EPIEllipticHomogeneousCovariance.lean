import EPIEllipticHomogeneousGradedPencil

/-! A diagonal rescaling on the input and a swap of the target variables give the reversed coefficients, without a binomial expansion. -/
namespace EPI.Elliptic.Homogeneous
noncomputable section
set_option autoImplicit false
open Finset
variable {S R : Type*} [CommRing S] [CommRing R] {n m : ℕ}


theorem form_diagonal (φ ψ : S →+* R) (v : Fin (n+1) → S) (a u : R)
    (h : ∀ i, ψ (v i) * u^i.val = a * φ (v i)) (x y : R) :
    form ψ v x (u*y) = a * form φ v x y := by
  rw [form,form,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow,← mul_assoc,mul_right_comm (ψ (v i)),h]
  ring

open Polynomial

theorem pencil_swap (φ ψ : S →+* R) (v : Fin (n+1) → S) (l r b c : S) (a u t : R)
    (hl : ψ l = u * φ r) (hr : ψ r = u * t * φ l)
    (hb : ψ b = φ c) (hc : ψ c = t * φ b)
    (h : ∀ i, ψ (v i) * u^i.val = a * φ (v i)) (i : Fin (n+1)) :
    ψ (changeBasis l r b c v i) = a * (φ (changeBasis l r b c v i.rev) * t^i.val) := by
  have e : form (C.comp ψ) (changeBasis l r b c v) 1 X =
      C a * form (C.comp φ) (changeBasis l r b c v) (C t * X) 1 := by
    rw [form_change,form_change]
    have e₁ : (C.comp ψ) b * 1 + (C.comp ψ) c * X =
        (C.comp φ) b * (C t * X) + (C.comp φ) c * 1 := by
      simp only [RingHom.comp_apply,hb,hc,map_mul]
      ring
    have e₂ : (C.comp ψ) l * 1 + (C.comp ψ) r * X =
        C u * ((C.comp φ) l * (C t * X) + (C.comp φ) r * 1) := by
      simp only [RingHom.comp_apply,hl,hr,map_mul]
      ring
    rw [e₁,e₂]
    apply form_diagonal
    intro j
    simpa only [RingHom.comp_apply,map_mul,map_pow] using congrArg (C : R →+* R[X]) (h j)
  rw [← form_coeff ψ (changeBasis l r b c v) i,e,← form_reverse,form_scaled_coeff]

end
end EPI.Elliptic.Homogeneous
