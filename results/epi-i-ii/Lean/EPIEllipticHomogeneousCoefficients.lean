import EPIEllipticHomogeneousLinePowers

/-! Homogeneous identities after substitution can be checked or recovered over a single polynomial algebra. -/
namespace EPI.Elliptic.Homogeneous
noncomputable section
set_option autoImplicit false
open Finset
variable {S R : Type*} [CommRing S] [CommRing R] {n m : ℕ}


open Polynomial

theorem form_coeff (φ : S →+* R) (v : Fin (n+1) → S) (i : Fin (n+1)) :
    (form (C.comp φ) v 1 X).coeff i.val = φ (v i) := by
  simp [form,Fin.val_inj]

theorem form_ext (φ ψ : S →+* R) (v w : Fin (n+1) → S)
    (e : form (C.comp φ) v 1 X = form (C.comp ψ) w 1 X) (i : Fin (n+1)) :
    φ (v i) = ψ (w i) := by
  rw [← form_coeff φ v i,← form_coeff ψ w i,e]

theorem form_scaled_coeff (φ : S →+* R) (v : Fin (n+1) → S) (i : Fin (n+1)) (a t : R) :
    (C a * form (C.comp φ) v 1 (C t * X)).coeff i.val = a * (φ (v i) * t^i.val) := by
  have e : form (C.comp φ) v 1 (C t * X) =
      form (C.comp (RingHom.id R)) (n:=n) (fun j => φ (v j) * t^j.val) 1 X := by
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_pow,mul_assoc]
  rw [coeff_C_mul,e,form_coeff]
  rfl

theorem form_zero_of_change [IsDomain R] (φ : S →+* R) (v : Fin (n+1) → S) (l r b c : S)
    (d : φ b * φ r - φ c * φ l ≠ 0) (e : ∀ i, φ (changeBasis l r b c v i) = 0) :
    ∀ i, φ (v i) = 0 := by
  let δ := φ b * φ r - φ c * φ l
  let x : Polynomial R := C (φ r) - C (φ c) * X
  let y : Polynomial R := C (φ b) * X - C (φ l)
  have k : form (C.comp φ) (changeBasis l r b c v) x y = 0 := by simp [form,e]
  have a : (C.comp φ) b * x + (C.comp φ) c * y = C δ * 1 := by
    simp only [x,y,δ,RingHom.comp_apply,map_sub,map_mul]
    ring
  have u : (C.comp φ) l * x + (C.comp φ) r * y = C δ * X := by
    simp only [x,y,δ,RingHom.comp_apply,map_sub,map_mul]
    ring
  rw [form_change,a,u,form_scale] at k
  have w : (C δ : Polynomial R) ≠ 0 := fun z => d (C_eq_zero.mp z)
  have h := (mul_eq_zero.mp k).resolve_left (pow_ne_zero n w)
  intro i
  rw [← form_coeff φ v i,h,coeff_zero]

end
end EPI.Elliptic.Homogeneous
