import EPICobleOppositeHomogeneousRuling

/-! The literal eigen-coordinates X₁∓ψX₀ are invertible before any
fractional order computation; the only scalar denominators are 2
and 2ψ. -/
noncomputable section
namespace EPI.CobleOppositeRuling
open MvPolynomial
set_option autoImplicit false
universe u
variable {L : Type u} [Field L]

abbrev eigenCoordinateInsert (ψ : L) : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
  aeval (Fin.cases (X 1-C ψ*X 0) (fun _ => X 1+C ψ*X 0))

abbrev eigenCoordinateExtract (ψ : L) : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
  rulingChange (-(2*ψ)⁻¹) (2*ψ)⁻¹ (2 : L)⁻¹ (2 : L)⁻¹

theorem eigenCoordinateInsert_X_zero (ψ : L) :
    eigenCoordinateInsert ψ (X 0) = X 1-C ψ*X 0 := MvPolynomial.aeval_X _ _

theorem eigenCoordinateInsert_X_one (ψ : L) :
    eigenCoordinateInsert ψ (X 1) = X 1+C ψ*X 0 := MvPolynomial.aeval_X _ _

private theorem eigenCoordinateExtract_X_zero (ψ : L) :
    eigenCoordinateExtract ψ (X 0) = C (-(2*ψ)⁻¹)*X 0+C (2*ψ)⁻¹*X 1 := MvPolynomial.aeval_X _ _

private theorem eigenCoordinateExtract_X_one (ψ : L) :
    eigenCoordinateExtract ψ (X 1) = C ((2 : L)⁻¹)*X 0+C ((2 : L)⁻¹)*X 1 := MvPolynomial.aeval_X _ _

theorem eigenCoordinate_insert_extract (ψ : L) (h₂ : (2:L) ≠ 0) (hψ : ψ ≠ 0) :
    (eigenCoordinateInsert ψ).comp (eigenCoordinateExtract ψ) = AlgHom.id L _ := by
  let μ : L := (2*ψ)⁻¹
  let ν : L := (2 : L)⁻¹
  have hμ : μ*(2*ψ)=1 := inv_mul_cancel₀ (mul_ne_zero h₂ hψ)
  have hν : ν*2=1 := inv_mul_cancel₀ h₂
  let F := eigenCoordinateInsert ψ
  let P := MvPolynomial (Fin 2) L
  let D : L →+* P := MvPolynomial.C
  let x₀ : P := X (0 : Fin 2)
  let x₁ : P := X (1 : Fin 2)
  have hD₂ : D (2 : L) = (2 : P) := map_ofNat D 2
  have hμD : D (μ*(2*ψ)) = D μ*((2 : P)*D ψ) :=
    (map_mul D μ (2*ψ)).trans (congrArg (D μ * ·)
      ((map_mul D (2 : L) ψ).trans (congrArg (· * D ψ) hD₂)))
  have hνD : D (ν*2) = D ν*(2 : P) :=
    (map_mul D ν (2 : L)).trans (congrArg (D ν * ·) hD₂)
  have hC (q : L) : F (C q) = C q := F.commutes q
  apply MvPolynomial.algHom_ext
  intro j
  fin_cases j
  · change F (eigenCoordinateExtract ψ (X 0)) = X 0
    rw [eigenCoordinateExtract_X_zero,map_add,map_mul,map_mul,hC,hC]
    change C (-μ)*F (X 0)+C μ*F (X 1) = X 0
    rw [show F (X 0) = X 1-C ψ*X 0 from eigenCoordinateInsert_X_zero ψ,
        show F (X 1) = X 1+C ψ*X 0 from eigenCoordinateInsert_X_one ψ]
    change D (-μ)*(x₁-D ψ*x₀)+D μ*(x₁+D ψ*x₀) = x₀
    calc
      _ = D (μ*(2*ψ))*x₀ := by
        rw [hμD,map_neg D]
        ring
      _ = _ := by rw [hμ,map_one,one_mul]
  · change F (eigenCoordinateExtract ψ (X 1)) = X 1
    rw [eigenCoordinateExtract_X_one,map_add,map_mul,map_mul,hC]
    change C ν*F (X 0)+C ν*F (X 1) = X 1
    rw [show F (X 0) = X 1-C ψ*X 0 from eigenCoordinateInsert_X_zero ψ,
        show F (X 1) = X 1+C ψ*X 0 from eigenCoordinateInsert_X_one ψ]
    change D ν*(x₁-D ψ*x₀)+D ν*(x₁+D ψ*x₀) = x₁
    calc
      _ = D (ν*2)*x₁ := by
        rw [hνD]
        ring
      _ = _ := by rw [hν,map_one,one_mul]

end EPI.CobleOppositeRuling
