import EPIPaperISexticOriginalOppositeParity

/-! The literal (13.5) basis calculation before dividing by the
original determinant. It holds in any K-algebra used for a local square
root; the existence of the specific complete-base root and its order
are not presumed in the projective geometry. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open Polynomial
universe u v
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {R : Type v} [CommRing R]

/-- Actual first ruling coordinate in (13.5). -/
def originalSexticRulingFirst (φ : K →+* R) (A B : K[X]) (y z : R) : R :=
  (A.map φ).eval z + y*(B.map φ).eval z

/-- Actual second ruling coordinate in (13.5). -/
def originalSexticRulingSecond (φ : K →+* R) (A B : K[X]) (y z : R) : R :=
  z*(B.map φ).eval z + y*(A.map φ).eval z

/-- In the local frame `e=y−ψ, f=y+ψ` at a square root of the true
base variable, both transformed linear forms have the exact
original P(±ψ)² multipliers. -/
theorem originalSexticRulingDiagonalAtSquare (φ : K →+* R) (A B : K[X])
    (hAB : A.comp (X^2) + X*B.comp (X^2) =
      (EPI.Roster.product (originalSexticOppositeContact K))^2)
    (y z ψ : R) (hψ : ψ^2 = z) :
    let P := (EPI.Roster.product (originalSexticOppositeContact K)).map φ
    let S₀ := originalSexticRulingFirst φ A B y z
    let S₁ := originalSexticRulingSecond φ A B y z
    S₁-ψ*S₀ = (P.eval (-ψ))^2 * (y-ψ) ∧
      S₁+ψ*S₀ = (P.eval ψ)^2 * (y+ψ) := by
  subst z
  let P := EPI.Roster.product (originalSexticOppositeContact K)
  let C₀ := (A.map φ).eval (ψ^2)
  let C₁ := (B.map φ).eval (ψ^2)
  have hp := congrArg (fun F : K[X] => (F.map φ).eval ψ) hAB
  have hm := congrArg (fun F : K[X] => (F.map φ).eval (-ψ)) hAB
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_X,
    Polynomial.map_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_pow, Polynomial.eval_X] at hp hm
  rw [neg_sq] at hm
  change (ψ^2*C₁ + y*C₀) - ψ*(C₀+y*C₁) = ((P.map φ).eval (-ψ))^2*(y-ψ) ∧
    (ψ^2*C₁ + y*C₀) + ψ*(C₀+y*C₁) = ((P.map φ).eval ψ)^2*(y+ψ)
  have hplus : C₀+ψ*C₁ = ((P.map φ).eval ψ)^2 := hp
  have hminus : C₀+(-ψ)*C₁ = ((P.map φ).eval (-ψ))^2 := hm
  constructor
  · linear_combination (y-ψ) * hminus
  · linear_combination (y+ψ) * hplus

/-- The exact homogeneous monomial substitution in the two diagonal
frames; exponent `j` is the original e-exponent, not a rectangle index. -/
theorem originalSexticRulingDiagonalPower (φ : K →+* R) (A B : K[X])
    (hAB : A.comp (X^2) + X*B.comp (X^2) =
      (EPI.Roster.product (originalSexticOppositeContact K))^2)
    (y z ψ : R) (hψ : ψ^2 = z) (h j : ℕ) :
    let P := (EPI.Roster.product (originalSexticOppositeContact K)).map φ
    let S₀ := originalSexticRulingFirst φ A B y z
    let S₁ := originalSexticRulingSecond φ A B y z
    (S₁-ψ*S₀)^j * (S₁+ψ*S₀)^(h-j) =
      ((P.eval (-ψ))^2)^j * ((P.eval ψ)^2)^(h-j) * ((y-ψ)^j*(y+ψ)^(h-j)) := by
  obtain ⟨he,hf⟩ := originalSexticRulingDiagonalAtSquare φ A B hAB y z ψ hψ
  dsimp only
  rw [he,hf]
  simp only [mul_pow]
  ring

/-- One and the same pair of actual parity parts gives both diagonal
identities for every base square, with no further hypothesis on P. -/
theorem originalSexticRulingParityFrame (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ A B : K[X], A^2-X*B^2 = (originalSexticSquaredBranchProduct K)^2 ∧
      ∀ (φ : K →+* R) (y ψ : R),
        let P := (EPI.Roster.product (originalSexticOppositeContact K)).map φ
        let S₀ := originalSexticRulingFirst φ A B y (ψ^2)
        let S₁ := originalSexticRulingSecond φ A B y (ψ^2)
        S₁-ψ*S₀ = (P.eval (-ψ))^2*(y-ψ) ∧
          S₁+ψ*S₀ = (P.eval ψ)^2*(y+ψ) := by
  obtain ⟨A,B,hAB,hdet⟩ := originalSexticParityDeterminant K
  refine ⟨A,B,hdet,?_⟩
  intro φ y ψ
  exact originalSexticRulingDiagonalAtSquare φ A B hAB y (ψ^2) ψ rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
