import EPICobleOppositeHomogeneousRuling

/-! Only the literal two eigen-forms, with exponents j and h−j, enter
the local completed coefficient order calculation. -/
noncomputable section
namespace EPI.CobleOppositeRuling
open MvPolynomial
set_option autoImplicit false
universe u
variable {L : Type u} [Field L]

def oppositeEigenMinus (ψ : L) : MvPolynomial (Fin 2) L := X 1 - C ψ * X 0
def oppositeEigenPlus (ψ : L) : MvPolynomial (Fin 2) L := X 1 + C ψ * X 0

theorem ruling_eigenMinus (ψ z A B m : L) (hz : z = ψ^2) (hm : m^2 = A-ψ*B) :
    rulingChange A B (z*B) A (oppositeEigenMinus ψ) = C (m^2) * oppositeEigenMinus ψ := by
  let r := rulingChange A B (z*B) A
  have h₀ : r (X 0) = C A*X 0 + C B*X 1 := MvPolynomial.aeval_X _ _
  have h₁ : r (X 1) = C (z*B)*X 0 + C A*X 1 := MvPolynomial.aeval_X _ _
  have hC : r (C ψ) = C ψ := r.commutes ψ
  change r (X 1-C ψ*X 0) = C (m^2)*(X 1-C ψ*X 0)
  rw [map_sub,map_mul,h₁,hC,h₀,hm,hz]
  simp only [map_mul,map_sub,map_pow]
  ring

theorem ruling_eigenPlus (ψ z A B p : L) (hz : z = ψ^2) (hp : p^2 = A+ψ*B) :
    rulingChange A B (z*B) A (oppositeEigenPlus ψ) = C (p^2) * oppositeEigenPlus ψ := by
  let r := rulingChange A B (z*B) A
  have h₀ : r (X 0) = C A*X 0 + C B*X 1 := MvPolynomial.aeval_X _ _
  have h₁ : r (X 1) = C (z*B)*X 0 + C A*X 1 := MvPolynomial.aeval_X _ _
  have hC : r (C ψ) = C ψ := r.commutes ψ
  change r (X 1+C ψ*X 0) = C (p^2)*(X 1+C ψ*X 0)
  rw [map_add,map_mul,h₁,hC,h₀,hp,hz]
  simp only [map_mul,map_add,map_pow]
  ring

theorem ruling_scaled_homogeneous_eigenMonomial (ψ z A B m p s d : L) (j k : ℕ)
    (hz : z = ψ^2) (hm : m^2 = A-ψ*B) (hp : p^2 = A+ψ*B) :
    C s * rulingChange A B (z*B) A
      (C d * (oppositeEigenMinus ψ)^j * (oppositeEigenPlus ψ)^k) =
      C (s*m^(2*j)*p^(2*k)*d) * (oppositeEigenMinus ψ)^j * (oppositeEigenPlus ψ)^k := by
  let R := rulingChange A B (z*B) A
  have hC : R (C d) = C d := R.commutes d
  change C s * R (C d * (oppositeEigenMinus ψ)^j * (oppositeEigenPlus ψ)^k) = _
  rw [map_mul,map_mul,hC,map_pow,map_pow]
  rw [show R (oppositeEigenMinus ψ) = C (m^2) * oppositeEigenMinus ψ from ruling_eigenMinus ψ z A B m hz hm,
    show R (oppositeEigenPlus ψ) = C (p^2) * oppositeEigenPlus ψ from ruling_eigenPlus ψ z A B p hz hp]
  simp only [mul_pow,map_mul,map_pow,pow_mul]
  ring

end EPI.CobleOppositeRuling
