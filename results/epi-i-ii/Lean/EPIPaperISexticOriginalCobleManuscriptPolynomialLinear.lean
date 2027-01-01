import EPICobleOriginalGraphManuscriptColumns
import EPIPaperISexticOriginalCobleOppositeGraphRowQuotients
import EPICobleBivariateCoefficientTransposeLinear
import Mathlib.LinearAlgebra.Pi

/-! The original (13.2) graph expansion as one *linear* map on the
literal coefficient columns. The divisor is P(-X) to the signed
positive part, and all rows use the same original root polynomial. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open Polynomial EPIPaperI.CobleWBranchSeries EPI.CobleWeightedPolynomialSubspace
open scoped Polynomial BigOperators
set_option autoImplicit false
noncomputable section
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev CIndex (h p w : ℕ) := OriginalGraphColumnIndex h p w
private abbrev V (h p w : ℕ) := CIndex h p w → K
private abbrev PNeg := (originalCobleEulerAllBranchPolynomial K).comp (-Polynomial.X)

def originalCobleManuscriptU (h p w : ℕ) (v : V K h p w) (j : Fin (p+1)) :
    Polynomial.degreeLT K (originalGraphColumnCount h p w j) :=
  (Polynomial.degreeLTEquiv K (originalGraphColumnCount h p w j)).symm (fun k => v ⟨j,k⟩)

omit [CharZero K] [IsAlgClosed K] in
theorem original_Coble_manuscript_U_coeff (h p w : ℕ) (v : V K h p w)
    (j : Fin (p+1)) (k : Fin (originalGraphColumnCount h p w j)) :
    (originalCobleManuscriptU K h p w v j).val.coeff k.val = v ⟨j,k⟩ := by
  have h := congrFun ((Polynomial.degreeLTEquiv K (originalGraphColumnCount h p w j)).apply_symm_apply
    (fun k => v ⟨j,k⟩)) k
  exact h

omit [CharZero K] [IsAlgClosed K] in
private theorem manuscriptU_add (h p w : ℕ) (v r : V K h p w) (j : Fin (p+1)) :
    (originalCobleManuscriptU K h p w (v+r) j).val =
      (originalCobleManuscriptU K h p w v j).val + (originalCobleManuscriptU K h p w r j).val := by
  exact congrArg Subtype.val
    ((Polynomial.degreeLTEquiv K (originalGraphColumnCount h p w j)).symm.map_add
      (fun k => v ⟨j,k⟩) (fun k => r ⟨j,k⟩))

omit [CharZero K] [IsAlgClosed K] in
private theorem manuscriptU_smul (h p w : ℕ) (c : K) (v : V K h p w) (j : Fin (p+1)) :
    (originalCobleManuscriptU K h p w (c • v) j).val =
      c • (originalCobleManuscriptU K h p w v j).val := by
  exact congrArg Subtype.val
    ((Polynomial.degreeLTEquiv K (originalGraphColumnCount h p w j)).symm.map_smul
      c (fun k => v ⟨j,k⟩))

def originalCobleManuscriptPolynomialLinear (h p w : ℕ) (u₀ : ℤ) :
    V K h p w →ₗ[K] WChartRing K where
  toFun v := ∑ j : Fin (p+1), Polynomial.C
    ((PNeg K)^((u₀-2*(j.val : ℤ)).toNat)*(originalCobleManuscriptU K h p w v j).val)*
      (Z K-(Y K)^2)^j.val
  map_add' v r := by
    simp only [manuscriptU_add,mul_add,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c v := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [manuscriptU_smul,mul_smul_comm,←Polynomial.smul_C,smul_mul_assoc,RingHom.id_apply]

theorem original_Coble_manuscript_polynomial_readback (h p w : ℕ) (u₀ : ℤ) (v : V K h p w) :
    originalCobleManuscriptPolynomialLinear K h p w u₀ v =
      ∑ j : Fin (p+1), Polynomial.C
        ((PNeg K)^((u₀-2*(j.val : ℤ)).toNat)*(originalCobleManuscriptU K h p w v j).val)*
          (Z K-(Y K)^2)^j.val := rfl

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
