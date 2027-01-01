import EPIEllipticHomogeneousScalarTranslation

/-! Each numerator coefficient vanishes to order n at the mark. This uses only the differences of the columns and the n-i part of the scalar orders. -/
namespace EPI.Elliptic.Homogeneous
noncomputable section
set_option autoImplicit false
open Finset
variable {S R : Type*} [CommRing S] [CommRing R] {n m : ℕ}

open EPI.Incidence.Coble.TwoWeights
variable {K : Type*} [Field K]
local notation "P₀" => PowerSeries K



theorem form_order {v : Fin (n+1) → P₀} {l r b c t : P₀} {u : ℕ → ℕ}
    (h : Scalar.test t 1 u v) (hl : t ∣ l-b) (hr : t ∣ r-c)
    (φ : P₀ →+* R) (x y : R) :
    φ t ^ n ∣ form φ (changeBasis l r (-b) (-c) v) x y := by
  rw [form_change_undo,form]
  have d : φ t ∣ (φ l-φ b)*x + (φ r-φ c)*y := by
    rw [← map_sub,← map_sub]
    exact dvd_add (dvd_mul_of_dvd_left (map_dvd φ hl) _) (dvd_mul_of_dvd_left (map_dvd φ hr) _)
  apply Finset.dvd_sum
  intro i _
  have hi : t^(n-i.val) ∣ shift 1 (-1) v i :=
    (pow_dvd_pow t (Nat.le_add_right _ _)).trans (h i)
  have hi' := map_dvd φ hi
  rw [map_pow] at hi'
  have e : φ t ^ n = φ t ^ (n-i.val) * φ t ^ i.val := by
    rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]
  rw [e]
  exact mul_dvd_mul (dvd_mul_of_dvd_left hi' _) (pow_dvd_pow_of_dvd d _)

theorem numerator_order {v : Fin (n+1) → P₀} {l r b c t : P₀} {u : ℕ → ℕ}
    (h : Scalar.test t 1 u v) (hl : t ∣ l-b) (hr : t ∣ r-c) (i : Fin (n+1)) :
    t ^ n ∣ changeBasis l r (-b) (-c) v i := by
  let φ := Polynomial.C.comp (RingHom.id P₀)
  obtain ⟨p,hp⟩ := form_order h hl hr φ 1 Polynomial.X
  rw [← map_pow] at hp
  have e := congrArg (fun v : Polynomial P₀ => v.coeff i.val) hp
  dsimp only [φ] at e
  rw [form_coeff,RingHom.comp_apply,Polynomial.coeff_C_mul] at e
  exact ⟨_,e⟩

end
end EPI.Elliptic.Homogeneous
