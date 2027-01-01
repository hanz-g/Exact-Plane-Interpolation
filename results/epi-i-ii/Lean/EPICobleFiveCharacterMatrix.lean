import EPICobleFiveCharacterKernel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Reindex the same finite set of columns by its character, and
compare the literal matrix with the five-block system. Arbitrary
nonzero row scales do not change its kernel. This is the exact
symbolic rank transfer used after proving the actual row covariance. -/
noncomputable section
namespace EPI.CobleFiveCharacterKernel
open scoped BigOperators
open Matrix
set_option autoImplicit false
universe u v w
variable (K : Type u) [Field K]
attribute [local instance] Classical.propDecidable
variable {C : Type v} [Fintype C] {R : Type w} [Fintype R]

abbrev ChrCol (chi : C→Fin 5) (k : Fin 5) := {c : C // chi c=k}

def characterColumnEquiv (chi : C→Fin 5) :
    (Σ k : Fin 5, ChrCol chi k) ≃ C where
  toFun a := a.2.val
  invFun c := ⟨chi c,⟨c,rfl⟩⟩
  left_inv a := by
    rcases a with ⟨k,⟨c,h⟩⟩
    subst k
    rfl
  right_inv c := rfl

def characterColumnLinearEquiv (chi : C→Fin 5) :
    (C→K) ≃ₗ[K] (∀ k : Fin 5, ChrCol chi k→K) where
  toFun a k c := a c.val
  invFun a c := a (chi c) ⟨c,rfl⟩
  left_inv a := rfl
  right_inv a := by
    funext k x
    rcases x with ⟨c,h⟩
    subst k
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem character_sum_fibers (chi : C→Fin 5) (f : C→K) :
    ∑ c, f c = ∑ k : Fin 5, ∑ c : ChrCol chi k, f c.val := by
  classical
  rw [←Fintype.sum_sigma']
  exact (Fintype.sum_equiv (characterColumnEquiv chi) _ _ (fun _ => rfl)).symm

def characterBlockMatrix (chi : C→Fin 5) (B : Matrix R C K) (k : Fin 5) :
    Matrix R (ChrCol chi k) K := fun r c => B r c.val

def characterFullMatrix (chi : C→Fin 5) (B : Matrix R C K)
    (rho : Fin 5→K) (s : Fin 5×R→K) : Matrix (Fin 5×R) C K :=
  fun r c => s r * rho r.1^(chi c).val * B r.2 c

omit [Fintype R] in
theorem character_full_mulVec_eq (chi : C→Fin 5) (B : Matrix R C K)
    (rho : Fin 5→K) (s : Fin 5×R→K) (x : C→K) (j : Fin 5) (r : R) :
    (characterFullMatrix K chi B rho s *ᵥ x) (j,r) =
      s (j,r) * fiveCharacterRows K (fun k => (characterBlockMatrix K chi B k).mulVecLin)
        rho (characterColumnLinearEquiv K chi x) (j,r) := by
  classical
  rw [fiveCharacterRows_apply]
  change (∑ c, (s (j,r)*rho j^(chi c).val*B r c)*x c) =
    s (j,r)*∑ k : Fin 5, rho j^k.val * ∑ c : ChrCol chi k, B r c.val*x c.val
  rw [character_sum_fibers K chi]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro c _
  rw [c.property]
  ring

omit [Fintype R] in
theorem character_full_kernel_iff (chi : C→Fin 5) (B : Matrix R C K)
    (rho : Fin 5→K) (s : Fin 5×R→K) (hs : ∀ r, s r≠0) (x : C→K) :
    x∈LinearMap.ker (characterFullMatrix K chi B rho s).mulVecLin ↔
      characterColumnLinearEquiv K chi x∈
        LinearMap.ker (fiveCharacterRows K (fun k => (characterBlockMatrix K chi B k).mulVecLin) rho) := by
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    funext r
    have he := congrFun h r
    rw [Matrix.mulVecLin_apply,character_full_mulVec_eq K chi B rho s x r.1 r.2] at he
    exact (mul_eq_zero.mp he).resolve_left (hs r)
  · intro h
    funext r
    rw [Matrix.mulVecLin_apply,character_full_mulVec_eq K chi B rho s x r.1 r.2,h]
    exact mul_zero _

def characterFullKernelEquiv (chi : C→Fin 5) (B : Matrix R C K)
    (rho : Fin 5→K) (s : Fin 5×R→K) (hs : ∀ r, s r≠0) :
    LinearMap.ker (characterFullMatrix K chi B rho s).mulVecLin ≃ₗ[K]
      LinearMap.ker (fiveCharacterRows K (fun k => (characterBlockMatrix K chi B k).mulVecLin) rho) :=
  { toFun := fun x => ⟨characterColumnLinearEquiv K chi x.val,
      (character_full_kernel_iff K chi B rho s hs x.val).mp x.property⟩
    invFun := fun x => ⟨(characterColumnLinearEquiv K chi).symm x.val,
      (character_full_kernel_iff K chi B rho s hs _).mpr
        (by simpa only [LinearEquiv.apply_symm_apply] using x.property)⟩
    left_inv := fun x => Subtype.ext ((characterColumnLinearEquiv K chi).symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext ((characterColumnLinearEquiv K chi).apply_symm_apply x.val)
    map_add' := fun x y => Subtype.ext ((characterColumnLinearEquiv K chi).map_add x.val y.val)
    map_smul' := fun a x => Subtype.ext ((characterColumnLinearEquiv K chi).map_smul a x.val) }

omit [Fintype R] in
theorem character_full_kernel_finrank_eq_sum (chi : C→Fin 5) (B : Matrix R C K)
    (rho : Fin 5→K) (hrho : Function.Injective rho) (s : Fin 5×R→K) (hs : ∀ r, s r≠0) :
    Module.finrank K (LinearMap.ker (characterFullMatrix K chi B rho s).mulVecLin) =
      ∑ k : Fin 5, Module.finrank K (LinearMap.ker (characterBlockMatrix K chi B k).mulVecLin) :=
  (characterFullKernelEquiv K chi B rho s hs).finrank_eq.trans
    (five_character_kernel_finrank K (fun k => (characterBlockMatrix K chi B k).mulVecLin) rho hrho)

theorem character_full_nullity_eq_sum (chi : C→Fin 5) (B : Matrix R C K)
    (rho : Fin 5→K) (hrho : Function.Injective rho) (s : Fin 5×R→K) (hs : ∀ r, s r≠0) :
    Fintype.card C-(characterFullMatrix K chi B rho s).rank =
      ∑ k : Fin 5, (Fintype.card (ChrCol chi k)-(characterBlockMatrix K chi B k).rank) := by
  classical
  have hn {A : Type v} [Fintype A] {T : Type w} [Fintype T] (M : Matrix T A K) :
      Fintype.card A-M.rank=Module.finrank K (LinearMap.ker M.mulVecLin) := by
    have he := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card] at he
    omega
  rw [hn,character_full_kernel_finrank_eq_sum K chi B rho hrho s hs]
  apply Finset.sum_congr rfl
  intro k _
  exact (hn (characterBlockMatrix K chi B k)).symm

end EPI.CobleFiveCharacterKernel
