import EPI.FastSmoothFirstMatrix

/-! Clear denominators using one common degree for the twelve rows. The same power of the axis occurs in every summand, independently of the chosen upper degree bound. -/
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

def rowsSum (x : Point K) (d : ℕ) (W : Levels → R K) (a b : Bin K) :=
  ∑ i, jetTrace x d (1+2*i.val) (W i) * a^i.rev.val * (Image.V x 0^6 * b)^i.val

theorem common_power (a : Rat K) (i : Levels) :
    a^(1+2*i.val) * (a^2)^i.rev.val = a^23 := by
  rw [← pow_mul,← pow_add,show 1+2*i.val+2*i.rev.val = 23 by
    have h := BiranII.rev_total i
    omega]

theorem sum_cleared (x : Point K) (k : ∀ i, (W₀ i).totalDegree ≤ d)
    (o : ∀ i : Levels, W₀ i ∈ markedIdeal (0,0) ^ (1+2*i.val)) (a b : Bin K) :
    inc (Image.V x 0)^d * atPair (inc (axis K)^2 * inc a) (inc (Image.V x 0)^6 * inc b)
      (Seam.polynomial (atNode x ∘ W₀)) = inc (axis K)^23 * inc (rowsSum x d W₀ a b) := by
  rw [eval_poly,rowsSum,map_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Function.comp_apply,← mul_assoc,← mul_assoc,cleared_jet x d (k i) (o i),
    mul_pow (inc (axis K)^2),← common_power _ i]
  simp only [map_mul,map_pow]
  ring

theorem remove_power (x : Point K) (f q : Bin K) (d : ℕ)
    (l : inc (Image.V x 0)^d * (common x * (inc (axis K)^2)^11 * inc q) =
      inc (axis K)^23 * inc f) :
    (Image.V x 0 * Cusp.finite x) * f = Image.V x 0 ^ d * q := by
  have e : (inc (Image.V x 0) * inc (Cusp.finite x)) * common x = inc (axis K) :=
    mul_div_cancel₀ _ (mul_ne_zero (inc_ne (chart_ne _)) (inc_ne (finite_ne _)))
  apply inc_inj
  apply mul_left_cancel₀ (pow_ne_zero 23 (inc_ne (axis_nonzero K)))
  simp only [map_mul,map_pow]
  rw [mul_left_comm _ (_*_ ) (inc f),← l]
  linear_combination inc (Image.V x 0)^d * (inc (axis K)^2)^11 * inc q * e

end
end EPI.Incidence.Coble.FastSmooth
