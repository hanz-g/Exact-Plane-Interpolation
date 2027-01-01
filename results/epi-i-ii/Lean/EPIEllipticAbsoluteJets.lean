import EPIEllipticJetCoefficients

/-! Finite jets of a possibly infinite Taylor series. The kernel commutes with every extension, without choosing a topology. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries Module LinearMap
open scoped TensorProduct Classical
variable {S : Type*} [Field S] {L : Type*} [Field L] [Algebra S L]
    {V : Type*} [AddCommGroup V] [Module S V] {n : ℕ} {m : ℕ → ℤ}

variable (L)

theorem readJet_extend (F : V →ₗ[S] Rows S n) (m : ℕ → ℤ) :
    readJet m (extendRows L F) =
    (TensorProduct.piScalarRight S L L (Index n m)).toLinearMap.comp
      ((readJet m F).baseChange L) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    funext y
    rw [readJet_eq,extendRows_tmul,coeff_smul,coeff_map,LinearMap.comp_apply,
        LinearMap.baseChange_tmul,LinearEquiv.coe_toLinearMap,TensorProduct.piScalarRight_apply,
        TensorProduct.piScalarRightHom_tmul]
    change a * algebraMap S L (coeff y.2.val (F v y.1)) = readJet m F v y • a
    rw [Algebra.smul_def,readJet_eq,mul_comm]
  | add x y p q => rw [map_add,map_add,p,q]

theorem kernel_extend (F : V →ₗ[S] Rows S n) (m : ℕ → ℤ) :
    ker (readJet m (extendRows L F)) = ker ((readJet m F).baseChange L) := by
  rw [readJet_extend,LinearEquiv.ker_comp]

theorem rank_extend (F : V →ₗ[S] Rows S n) (m : ℕ → ℤ) :
    finrank L (ker (readJet m (extendRows L F))) =
    finrank S (ker (readJet m F)) := by
  have e : (L ⊗[S] ker (readJet m F)) ≃ₗ[L] ker ((readJet m F).baseChange L) :=
    tensorKerEquiv L L _
  rw [kernel_extend,← e.finrank_eq,finrank_baseChange]

end
end EPI.Elliptic
