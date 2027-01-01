import EPI.SeamNewtonFour

/-! The eleven-root identities and the centered moments written as power sums. -/
namespace EPI.Incidence.Coble.NewtonFrame
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame
open Polynomial Bridge
variable {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {f : ι → A} {g : ι → K}
variable {p : Polynomial K} {a b c d : K} {e : FieldOfDefinition →+* K}
variable {m n : ℕ}

variable {h : Fin 11 → K} {F : Polynomial A}

theorem eleven (f : Fin 11 → K) :
    let P := nodes f univ
    let u := ∑ i, f i
    let v := ∑ i, (f i)^2
    let w := ∑ i, (f i)^3
    P.coeff 11 = 1 ∧ P.coeff 10 = -u ∧
      2 * P.coeff 9 = u^2-v ∧
      6 * P.coeff 8 = -u^3+3*u*v-2*w := by
  have h := first_four f univ
  dsimp only at h ⊢
  rw [card_univ,Fintype.card_fin,coeff_mul_X_pow,show 11+2=10+3 by decide,coeff_mul_X_pow,
    show 11+1=9+3 by decide,coeff_mul_X_pow] at h
  exact ⟨h.1,h.2.1,h.2.2.1,by rw [← coeff_mul_X_pow _ 3 8];exact h.2.2.2⟩

theorem second (f : Fin 11 → K) :
    moment f 2 = 121*(∑ i, (f i)^2) - 11*(∑ i, f i)^2 := by
  let t := ∑ i, f i
  have e (i) : (centered f i)^2 = 121*(f i)^2 - (22*t)*f i + t^2 := by
    rw [Moments.centered,Fintype.card_fin]
    dsimp [t]
    ring
  rw [moment]
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  dsimp [t]
  ring

theorem third (f : Fin 11 → K) :
    moment f 3 = 1331*(∑ i, (f i)^3) - 363*(∑ i, f i)*(∑ i, (f i)^2) + 22*(∑ i, f i)^3 := by
  let t := ∑ i, f i
  have e (i) : (centered f i)^3 =
      1331*(f i)^3 - (363*t)*(f i)^2 + (33*t^2)*f i - t^3 := by
    rw [Moments.centered,Fintype.card_fin]
    dsimp [t]
    ring
  rw [moment]
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  dsimp [t]
  ring
end
end EPI.Incidence.Coble.NewtonFrame
