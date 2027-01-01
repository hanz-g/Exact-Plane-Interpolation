import BiranIIActualTauFirstAttachingTopForm
import BiranIINativeAttachingBinaryProjectiveGroundSections

/-! The retained actual binary homogeneous forms have the literal
ordered coefficient identification, not merely the same dimension.
This is the exact target of the original native attaching trace. -/
namespace BiranII.NativeRetainedBinaryFormEquiv
open BiranII MvPolynomial
open BiranII.ActualTauFirstAttachingTopForm EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "G" => (MvPolynomial.homogeneousSubmodule RetainedLabels k)

def retainedBinaryMonomial (d : ℕ) (a : Fin (d+1)) : G d :=
  ⟨X (retainedAxis 0) ^ a.val * X (retainedAxis 1) ^ a.rev.val,by
    have h0 : (X (retainedAxis 0) : MvPolynomial RetainedLabels k) ∈ G 1 :=
      MvPolynomial.X_mem_homogeneousSubmodule (retainedAxis 0)
    have h1 : (X (retainedAxis 1) : MvPolynomial RetainedLabels k) ∈ G 1 :=
      MvPolynomial.X_mem_homogeneousSubmodule (retainedAxis 1)
    have hA : (X (retainedAxis 0) : MvPolynomial RetainedLabels k)^a.val ∈ G (a.val*1) := by
      simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded a.val h0
    have hB : (X (retainedAxis 1) : MvPolynomial RetainedLabels k)^a.rev.val ∈ G (a.rev.val*1) := by
      simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded a.rev.val h1
    have hdeg : a.val*1 + a.rev.val*1 = d := by simpa only [Nat.mul_one] using rev_total a
    have hAB : (X (retainedAxis 0) : MvPolynomial RetainedLabels k)^a.val *
        X (retainedAxis 1)^a.rev.val ∈ G (a.val*1 + a.rev.val*1) :=
      SetLike.mul_mem_graded hA hB
    simpa only [hdeg] using hAB⟩

def retainedBinaryFormMap (d : ℕ) : Layer k d →ₗ[k] G d where
  toFun c := ∑ a : Fin (d+1), c a • retainedBinaryMonomial k d a
  map_add' c c' := by
    simp [Finset.sum_add_distrib,add_smul]
  map_smul' r c := by
    simp [Finset.smul_sum,smul_smul]

theorem actual_retained_binary_form_polynomial (d : ℕ) (c : Layer k d) :
    (retainedBinaryFormMap k d c).val =
      ∑ a : Fin (d+1), C (c a) *
        (X (retainedAxis 0) ^ a.val * X (retainedAxis 1) ^ a.rev.val) := by
  simp only [retainedBinaryFormMap,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,
    Submodule.coe_smul,MvPolynomial.smul_eq_C_mul,retainedBinaryMonomial]

def retainedBinaryEvaluation (q : k × k) : RetainedLabels → k :=
  fun a => if a.val = some 0 then q.1 else q.2

theorem actual_retained_binary_form_value (d : ℕ) (c : Layer k d) (q : k × k) :
    MvPolynomial.eval (retainedBinaryEvaluation k q) (retainedBinaryFormMap k d c).val =
      homValue c q := by
  have h0 : retainedBinaryEvaluation k q (retainedAxis 0) = q.1 := by
    simp [retainedBinaryEvaluation,retainedAxis]
  have h1 : retainedBinaryEvaluation k q (retainedAxis 1) = q.2 := by
    simp [retainedBinaryEvaluation,retainedAxis]
  rw [actual_retained_binary_form_polynomial]
  simp only [map_sum,map_mul,map_pow,eval_C,eval_X,h0,h1,homValue,mul_assoc]

theorem actual_retained_binary_form_injective [Infinite k] (d : ℕ) :
    Function.Injective (retainedBinaryFormMap k d) := by
  intro c c' h
  have hVal (z : k) : homValue c (z,1) = homValue c' (z,1) :=
    (actual_retained_binary_form_value k d c (z,1)).symm.trans
      ((congrArg (fun F : G d => MvPolynomial.eval (retainedBinaryEvaluation k (z,1)) F.val) h).trans
        (actual_retained_binary_form_value k d c' (z,1)))
  have hPoly : polynomialChart k (d+1) c = polynomialChart k (d+1) c' :=
    Polynomial.funext fun z => (univ_chart c z).symm.trans ((hVal z).trans (univ_chart c' z))
  funext j
  exact (polynomialChart_coeff c j).symm.trans
    ((congrArg (fun f : Polynomial k => f.coeff j.val) hPoly).trans (polynomialChart_coeff c' j))

def nativeRetainedBinaryFormEquiv [Infinite k] (d : ℕ) : Layer k d ≃ₗ[k] G d := by
  let _ : Module.Finite k ↥(G d) := Module.Finite.of_fg
    (MvPolynomial.homogeneousSubmodule_fg RetainedLabels k d)
  have hcard : Fintype.card RetainedLabels = 2 := by decide
  have hdim : Module.finrank k ↥(G d) = d+1 := by
    rw [literalHomogeneousFinrank,hcard]
    have h : 2+d-1 = d+1 := by omega
    rw [h,Nat.choose_symm_add,Nat.choose_one_right]
  have hsource : Module.finrank k (Layer k d) = d+1 := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  exact LinearEquiv.ofInjectiveOfFinrankEq (retainedBinaryFormMap k d)
    (actual_retained_binary_form_injective k d) (hsource.trans hdim.symm)

theorem actual_native_retained_binary_form_equiv_value [Infinite k] (d : ℕ) (c : Layer k d) :
    (nativeRetainedBinaryFormEquiv k d c).val =
      ∑ a : Fin (d+1), C (c a) *
        (X (retainedAxis 0) ^ a.val * X (retainedAxis 1) ^ a.rev.val) :=
  actual_retained_binary_form_polynomial k d c

end
end BiranII.NativeRetainedBinaryFormEquiv
