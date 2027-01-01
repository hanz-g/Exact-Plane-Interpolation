import EPIPaperISexticOriginalCobleActualEulerThreePoleData

/-! Translated Euler class on exactly the three original physical pole
labels.  The class is chosen by the Laurent moments of (y+shift)^(-2),
not by reinterpreting an existing unshifted W or changing the marks. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleEulerPoleParameter_translated_weighted_moments (shift : K) :
    let a := originalCobleEulerPoleParameter K 0
    let b := originalCobleEulerPoleParameter K 1
    let c := originalCobleEulerPoleParameter K 2
    ∃ x y z : K,
      x + y + z = 0 ∧ a*x+b*y+c*z=1 ∧ a^2*x+b^2*y+c^2*z=-(2*shift) ∧
      Polynomial.C x * (Polynomial.X-Polynomial.C b) * (Polynomial.X-Polynomial.C c) +
        Polynomial.C y * (Polynomial.X-Polynomial.C a) * (Polynomial.X-Polynomial.C c) +
        Polynomial.C z * (Polynomial.X-Polynomial.C a) * (Polynomial.X-Polynomial.C b) =
          Polynomial.X - Polynomial.C (a+b+c+2*shift) := by
  let a := originalCobleEulerPoleParameter K 0
  let b := originalCobleEulerPoleParameter K 1
  let c := originalCobleEulerPoleParameter K 2
  let D := (a-b)*(a-c)*(b-c)
  let A := -(b+c+2*shift)*(b-c)
  let B := (a+c+2*shift)*(a-c)
  let C := -(a+b+2*shift)*(a-b)
  let x := A/D
  let y := B/D
  let z := C/D
  have hi := originalCobleEulerPoleParameter_injective K
  have hD : D ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr (fun h => (by decide : (0 : Fin 3) ≠ 1) (hi h)))
      (sub_ne_zero.mpr (fun h => (by decide : (0 : Fin 3) ≠ 2) (hi h))))
      (sub_ne_zero.mpr (fun h => (by decide : (1 : Fin 3) ≠ 2) (hi h)))
  have l₀ : A+B+C=0 := by dsimp only [A,B,C]; ring
  have l₁ : a*A+b*B+c*C=D := by dsimp only [A,B,C,D]; ring
  have l₂ : a^2*A+b^2*B+c^2*C=-(2*shift)*D := by dsimp only [A,B,C]; ring
  have h₀ : x+y+z=0 := by
    dsimp only [x,y,z]
    rw [← add_div, ← add_div, l₀, zero_div]
  have h₁ : a*x+b*y+c*z=1 := by
    dsimp only [x,y,z]
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, l₁, div_self hD]
  have h₂ : a^2*x+b^2*y+c^2*z=-(2*shift) := by
    dsimp only [x,y,z]
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, l₂]
    exact mul_div_cancel_right₀ _ hD
  refine ⟨x,y,z,h₀,h₁,h₂,?_⟩
  let S := a+b+c
  let e₂ := a*b+a*c+b*c
  have hA : b*c = a^2-S*a+e₂ := by dsimp only [S,e₂]; ring
  have hB : a*c = b^2-S*b+e₂ := by dsimp only [S,e₂]; ring
  have hC : a*b = c^2-S*c+e₂ := by dsimp only [S,e₂]; ring
  have hTail : x*(b*c)+y*(a*c)+z*(a*b) = -(S+2*shift) := by
    rw [hA,hB,hC]
    calc
      _ = (a^2*x+b^2*y+c^2*z)-S*(a*x+b*y+c*z)+e₂*(x+y+z) := by ring
      _ = -(S+2*shift) := by rw [h₀,h₁,h₂]; ring
  have hMiddle : x*(b+c)+y*(a+c)+z*(a+b) = -1 := by
    calc
      _ = S*(x+y+z)-(a*x+b*y+c*z) := by dsimp only [S]; ring
      _ = -1 := by rw [h₀,h₁]; ring
  have hp := congrArg (Polynomial.C (R := K)) h₀
  have hm := congrArg (Polynomial.C (R := K)) hMiddle
  have ht := congrArg (Polynomial.C (R := K)) hTail
  simp only [map_add,map_mul,map_neg,map_zero,map_one] at hp hm ht
  change Polynomial.C x * (Polynomial.X-Polynomial.C b) * (Polynomial.X-Polynomial.C c) +
        Polynomial.C y * (Polynomial.X-Polynomial.C a) * (Polynomial.X-Polynomial.C c) +
        Polynomial.C z * (Polynomial.X-Polynomial.C a) * (Polynomial.X-Polynomial.C b) =
          Polynomial.X - Polynomial.C (S+2*shift)
  calc
    _ = (Polynomial.C x + Polynomial.C y + Polynomial.C z) * Polynomial.X^2 -
        (Polynomial.C x * (Polynomial.C b + Polynomial.C c) +
          Polynomial.C y * (Polynomial.C a + Polynomial.C c) +
          Polynomial.C z * (Polynomial.C a + Polynomial.C b)) * Polynomial.X +
        (Polynomial.C x * (Polynomial.C b * Polynomial.C c) +
          Polynomial.C y * (Polynomial.C a * Polynomial.C c) +
          Polynomial.C z * (Polynomial.C a * Polynomial.C b)) := by ring
    _ = _ := by
      rw [hp,hm,ht]
      simp only [map_add,map_mul]; ring

end EPIPaperISexticProj.E0AlgebraicSpecialization
