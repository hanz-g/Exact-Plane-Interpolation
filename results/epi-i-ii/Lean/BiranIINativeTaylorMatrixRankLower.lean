import BiranIINativeUniversalTaylorJetMatrix
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Exact row count and rank-nullity for the actual specialized
universal étale Taylor matrix. The rows keep the original mark
labels and every order-zero mark contributes no rows. -/
namespace BiranII.NativeTaylorMatrixRankLower
open BiranII.NativeUniversalTaylorJetMatrix BiranII.NativeAffineMarkParameterRing
set_option autoImplicit false
noncomputable section
universe u
theorem actual_native_specialized_taylor_rank_lower
    {k F : Type u} [Field k] [Field F] [Algebra k F]
    {ι J : Type u} [Fintype ι] [Fintype J]
    (A : ι → CommAlgCat.{u} k)
    (φ : ∀ i, MvPolynomial (Fin 2) k →+* A i) (hφ : ∀ i, (φ i).Etale)
    (w : ι → ℕ) (f : ∀ i, J → A i) (q : ∀ i, A i →ₐ[k] F) :
    let M := (universalTaylorJetMatrix A φ hφ w f).map (parameterPoint A q).toRingHom
    M.rank + Module.finrank F (LinearMap.ker M.mulVecLin) = Fintype.card J ∧
    max ((Fintype.card J : ℤ) - (jetLength w : ℤ)) 0 ≤
      (Module.finrank F (LinearMap.ker M.mulVecLin) : ℤ) := by
  intro M
  have hs := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card] at hs
  have hrow : Fintype.card (JetRow w) = jetLength w :=
    EPIShared.ActualAtSitesMatrix.card_row w
  have hrank := M.rank_le_card_height
  rw [hrow] at hrank
  exact ⟨hs,by omega⟩
end
end BiranII.NativeTaylorMatrixRankLower
