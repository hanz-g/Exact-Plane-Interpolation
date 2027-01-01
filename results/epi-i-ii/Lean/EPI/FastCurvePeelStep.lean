import EPI.FastCurvePeel

/-! In a long expansion the first coefficient is determined only modulo j. Remove a lift of its marked jet and pass the error to the next coefficient. -/
namespace EPI.Incidence.Coble.FastCurve
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {W : Fin (m+1) → R K} {W' : Fin (m+1) → R L}
variable {b' : R L} {b₁ : R K}

variable (arc : Arc π) (zero : Related π 0 arc.step)
  (u₀ : Related π p₀.1 p₁.1) (u₁ : Related π p₀.2 p₁.2)
  (t : Coeff π j j') (e₀ : ExactOrder p₀ j 2) (e₁ : j' ∈ markedIdeal p₁ ^ 2)

include zero u₀ u₁ t e₀ in
theorem at_head (a : ∀ i, Coeff π (W i) (W' i)) (r : Coeff π b₁ b')
    (l : assemble j' arc.step W' + j' ^ (m+1) * b' ∈ markedIdeal p₁ ^ n) :
    W 0 + j*b₁ ∈ markedIdeal p₀ ^ (n-2*m) := by
  let R := polynomialLink π
  have c := R.add (assemble_coeff t a zero) (R.mul (R.pow t (m+1)) r)
  rw [assemble_zero,show W 0 * j^m + j^(m+1) * b₁ = j^m * (W 0 + j*b₁) by ring] at c
  exact (power_order e₀ _).cancel (order_le c u₀ u₁ l)

include zero u₀ u₁ t e₀ e₁ in
theorem next_order {Z : Fin (m+1+1) → R K} {Y : Fin (m+1+1) → R L}
    (a : ∀ i, Coeff π (Z i) (Y i)) (r : Coeff π b₁ b')
    (l : assemble j' arc.step Y + j' ^ (m+1+1) * b' ∈ markedIdeal p₁ ^ n) :
    ∃ c d, Coeff π c d ∧
      assemble j' arc.step (rest Y) + j' ^ (m+1) * d ∈ markedIdeal p₁ ^ n := by
  have h := at_head arc zero u₀ u₁ t e₀ a r l
  obtain ⟨g,g₁,g₂⟩ := lift_order u₀ u₁ h
  let R := polynomialLink π
  have y := R.sub (R.add (a 0) (R.mul t r)) g₂
  rw [sub_self] at y
  obtain ⟨c,d,v,w⟩ := step_div arc y
  refine ⟨c,d,v,step_order arc ?_⟩
  have p := Ideal.pow_mem_pow e₁ (m+1)
  rw [← pow_mul] at p
  have q := Ideal.mul_mem_mul p g₁
  rw [← pow_add] at q
  have b := Ideal.pow_le_pow_right (show n ≤ 2*(m+1) + (n-2*(m+1)) by omega) q
  rw [pop] at l
  convert (markedIdeal p₁ ^ n).sub_mem l b using 1
  linear_combination -j'^(m+1) * w

end
end EPI.Incidence.Coble.FastCurve
