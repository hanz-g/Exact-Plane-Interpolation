import EPIPaperISexticActualE0AlgebraicSpecialization

/-! Three distinct actual finite branches of the original normalization
supply an explicit rational representative for the Euler class.
The comparison with moving first-Rees normal equations is separate. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleEulerPoleIndex (i : Fin 3) : ActualE0BranchIndex :=
  (false, (0, ⟨i.val, i.isLt.trans (by decide : 3 < 5)⟩))

abbrev originalCobleEulerPoleParameter (i : Fin 3) : K :=
  EPI.Roster.embed K (EPI.Roster.model.branch (originalCobleEulerPoleIndex i))

theorem originalCobleEulerPoleParameter_injective :
    Function.Injective (originalCobleEulerPoleParameter K) := by
  intro i j h
  have e : originalCobleEulerPoleIndex i = originalCobleEulerPoleIndex j :=
    twenty_squares K (congrArg (fun z : K => z ^ 2) h)
  exact Fin.ext (congrArg (fun z : ActualE0BranchIndex => z.2.2.val) e)

theorem originalCobleEulerPoleParameter_weighted_moments :
    let a := originalCobleEulerPoleParameter K 0
    let b := originalCobleEulerPoleParameter K 1
    let c := originalCobleEulerPoleParameter K 2
    ∃ x y z : K,
      x + y + z = 0 ∧ a*x+b*y+c*z=1 ∧ a^2*x+b^2*y+c^2*z=0 ∧
      Polynomial.C x * (Polynomial.X-Polynomial.C b) * (Polynomial.X-Polynomial.C c) +
        Polynomial.C y * (Polynomial.X-Polynomial.C a) * (Polynomial.X-Polynomial.C c) +
        Polynomial.C z * (Polynomial.X-Polynomial.C a) * (Polynomial.X-Polynomial.C b) =
          Polynomial.X - Polynomial.C (a+b+c) := by
  let a := originalCobleEulerPoleParameter K 0
  let b := originalCobleEulerPoleParameter K 1
  let c := originalCobleEulerPoleParameter K 2
  let D := (a-b)*(a-c)*(b-c)
  let A := -(b+c)*(b-c)
  let B := (a+c)*(a-c)
  let C := -(a+b)*(a-b)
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
  have l₂ : a^2*A+b^2*B+c^2*C=0 := by dsimp only [A,B,C]; ring
  have h₀ : x+y+z=0 := by
    dsimp only [x,y,z]
    rw [← add_div, ← add_div, l₀, zero_div]
  have h₁ : a*x+b*y+c*z=1 := by
    dsimp only [x,y,z]
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, l₁, div_self hD]
  have h₂ : a^2*x+b^2*y+c^2*z=0 := by
    dsimp only [x,y,z]
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, l₂, zero_div]
  refine ⟨x,y,z,h₀,h₁,h₂,?_⟩
  let S := a+b+c
  let e₂ := a*b+a*c+b*c
  have hA : b*c = a^2-S*a+e₂ := by dsimp only [S,e₂]; ring
  have hB : a*c = b^2-S*b+e₂ := by dsimp only [S,e₂]; ring
  have hC : a*b = c^2-S*c+e₂ := by dsimp only [S,e₂]; ring
  have hTail : x*(b*c)+y*(a*c)+z*(a*b) = -S := by
    rw [hA,hB,hC]
    calc
      _ = (a^2*x+b^2*y+c^2*z)-S*(a*x+b*y+c*z)+e₂*(x+y+z) := by ring
      _ = -S := by rw [h₀,h₁,h₂]; ring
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
          Polynomial.X - Polynomial.C S
  calc
    _ = (Polynomial.C x + Polynomial.C y + Polynomial.C z) * Polynomial.X^2 -
        (Polynomial.C x * (Polynomial.C b + Polynomial.C c) +
          Polynomial.C y * (Polynomial.C a + Polynomial.C c) +
          Polynomial.C z * (Polynomial.C a + Polynomial.C b)) * Polynomial.X +
        (Polynomial.C x * (Polynomial.C b * Polynomial.C c) +
          Polynomial.C y * (Polynomial.C a * Polynomial.C c) +
          Polynomial.C z * (Polynomial.C a * Polynomial.C b)) := by ring
    _ = _ := by rw [hp,hm,ht]; ring

/-- After subtracting (Y−a−b−c)/P(Y) from Y⁻², the numerator
over the common denominator Y²P(Y) is literally linear. -/
theorem originalCobleEulerPole_at_infinity_correction :
    let a := originalCobleEulerPoleParameter K 0
    let b := originalCobleEulerPoleParameter K 1
    let c := originalCobleEulerPoleParameter K 2
    ((Polynomial.X-Polynomial.C a)*(Polynomial.X-Polynomial.C b)*(Polynomial.X-Polynomial.C c)) -
        Polynomial.X^2*(Polynomial.X-Polynomial.C (a+b+c)) =
      Polynomial.C (a*b+a*c+b*c)*Polynomial.X-Polynomial.C (a*b*c) := by
  dsimp only
  simp only [map_add,map_mul]
  ring

end EPIPaperISexticProj.E0AlgebraicSpecialization
