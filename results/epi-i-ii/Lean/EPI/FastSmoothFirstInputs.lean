import EPI.FastSmoothFirstRows

/-! Clear the two columns of the bridge matrix simultaneously. In the moved chart the resulting determinant is the square of the finite branch product. -/
namespace EPI.Incidence.Coble.FastSmooth
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {m : ℕ} {D : Fin (m+1) → H n K} {E : Fin (m+1) → H n L}
variable {t : K} {k : Fin n}
variable {x₀ : Point K} {r₀ w₁ : Levels → R K} {y₀ : Fin 2 → K}
variable {A₀ B₀ C₀ D₀ k₀ k₁ : K} {q₀ Q₀ : Bin K}
variable {w₂ g₂ : Levels → R L} {g₁ : Levels → R K}
variable {old moved : Ten → L × L} {S : Fin 3 → L}
variable {i₀ : Fin 2} {p₁ : K × K} {w₀ v₀ : Fin 2 → K}
variable {t₁ : Deformation π}
variable {k₁₀ : Ten}
variable {j₀ : Levels}
variable {s₀ : Data K} {s₁ : Data L} {i : Fin 2}
variable {H₀ : Bin K} {Y₀ : Fin 2 → Bin K}
variable {f₀ : R K} {s t₀ : Rat K} {W₀ : Levels → R K}

theorem cleared_jet (x : Point K) (d : ℕ) (u : q.totalDegree ≤ d)
    (l : q ∈ markedIdeal (0,0) ^ m) :
    inc (Image.V x 0)^d * atNode x q = inc (axis K)^m * inc (jetTrace x d m q) := by
  obtain ⟨G,h,rfl⟩ := lift_form u
  rw [affine_formula x h,Cusp.trace_formula h l x,map_mul,map_pow]

theorem first_column (l : Aligned x₀ f₀) (a b : Rat K) :
    atPair (inc (axis K)^2*a) (inc (Image.V x₀ 0)^6*b) (firstInput x₀ f₀) =
      inc (axis K)^2 * (inc (axis K)*a + inc (jetTrace x₀ 6 1 f₀)*b) := by
  have h := cleared_jet x₀ 6 l.degree l.order
  rw [pow_one] at h
  simp only [firstInput,map_add,map_mul,pair_const,pair_left,pair_right]
  linear_combination inc (axis K) * b * h

theorem second_column (l : Aligned x₀ f₀) (v : Seam.discrepancy x₀ f₀ = axis K * Q₀)
    (a b : Rat K) :
    atPair (inc (axis K)^2*a) (inc (Image.V x₀ 0)^6*b) (secondInput x₀ f₀) =
      inc (axis K)^2 * (inc (conic K)*a + inc Q₀*b) := by
  have h := cleared_jet x₀ 6 l.degree l.order
  rw [pow_one] at h
  have g := congrArg inc v
  rw [Seam.discrepancy,map_add,map_mul,map_pow,map_mul] at g
  have y : inc (Image.V x₀ 0)^6 * Seam.ratio x₀ = inc (Cusp.finite x₀)^2 :=
    mul_div_cancel₀ _ (pow_ne_zero _ (inc_ne (chart_ne _)))
  simp only [secondInput,map_add,map_mul,pair_const,pair_left,pair_right]
  linear_combination inc (axis K) * b * y + inc (conic K) * b * h + inc (axis K) * b * g

theorem determinant (v : Seam.discrepancy x₀ f₀ = axis K * Q₀) (z : Fin 2 → K) :
    eval z (axis K) * eval z Q₀ - eval z (jetTrace x₀ 6 1 f₀) * eval z (conic K) =
      eval z (Cusp.finite x₀)^2 := by
  rw [← map_mul,← v,Seam.discrepancy,map_add,map_mul,map_pow]
  ring

end
end EPI.Incidence.Coble.FastSmooth
