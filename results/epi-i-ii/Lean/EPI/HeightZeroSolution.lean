import EPI.SexticSystem
import EPI.LiftedRay

/-! Strip height zero. In the translated parameter, Φ₀ at a+1 is a².
The map from the polynomial solution to the direct ten-row test is
a linear equivalence, including for negative u. -/
namespace EPI.Roster.Rect
open EPI.Sextic EPI.Sextic.Sample Matrix Module LinearMap Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {Q : ℕ}

def flat (K : Type*) [Field K] (Q : ℕ) : (Col 0 Q → K) ≃ₗ[K] (Fin (Q+1) → K) where
  toFun v j := v (0,j)
  invFun w ij := w ij.2
  left_inv v := by
    funext ⟨i,j⟩
    exact congrArg (fun t : Fin 1 => v (t,j)) (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def phi (A : Contact → K) (e : Contact) := A e ^ 2

def shortMatrix (A : Contact → K) (r w Q : ℕ) :=
  full (plus A) (prefactor (plus A) (phi A) (-(r : ℤ)) w) (scale (plus A)) 0 Q 0 0

theorem short_factor (A : Contact → K) (r w j : ℕ) (e : Contact) :
    factor (plus A) (prefactor (plus A) (phi A) (-(r : ℤ)) w) (scale (plus A)) e (2*j) 0 =
      den (plus A) e ^ r * ((A e+1)^(2*j) / A e ^ (2*w)) := by
  rw [factor,prefactor,zpow_neg,zpow_natCast,_root_.mul_inv_rev,_root_.inv_inv,phi,← pow_mul,
    pow_zero,mul_one,div_eq_mul_inv,plus]
  ring

theorem short_action (A : Contact → K) (r w : ℕ) (v : Col 0 Q → K) (p : Pair) :
    (shortMatrix A r w Q *ᵥ v) (.inr p) = (twisted A r w (Q+1) *ᵥ flat K Q v) p := by
  rw [mulVec_apply_eq_sum,mulVec_apply_eq_sum,Fintype.sum_prod_type,Fin.sum_univ_one]
  apply Finset.sum_congr rfl
  intro j _
  change row _ _ _ 0 p.1 0 j.val (.matchAt p.2 0) * _ = _
  rw [row,show (binary K 0 0).coeff 0 = 1 by simp [binary],one_mul,zero_add,
      short_factor,short_factor]
  rfl

theorem short_kernel (A : Contact → K) (r w : ℕ) (v : Col 0 Q → K) :
    v ∈ ker (shortMatrix A r w Q).mulVecLin ↔
      flat K Q v ∈ ker (twisted A r w (Q+1)).mulVecLin := by
  simp only [mem_ker,mulVecLin_apply]
  constructor
  · intro h
    funext p
    rw [← short_action,h]
    rfl
  intro h
  funext p
  rcases p with ⟨_,i⟩ | p
  · exact Fin.elim0 i
  rw [short_action,h]
  rfl

def shortEquiv (A : Contact → K) (r w Q : ℕ)
    (sep : Function.Injective (fun e => -plus A e)) :
    system (plus A) (phi A) 0 Q (-(r : ℤ)) 0 w ≃ₗ[K] ker (twisted A r w (Q+1)).mulVecLin := by
  rw [system,show (-(r : ℤ)).toNat = 0 by omega]
  refine (solutionEquiv sep).trans ((flat K Q).ofSubmodules _ _ ?_)
  rw [Submodule.map_equiv_eq_comap_symm]
  ext v
  rw [Submodule.mem_comap]
  change (flat K Q).symm v ∈ ker (shortMatrix A r w Q).mulVecLin ↔ _
  rw [short_kernel,LinearEquiv.apply_symm_apply]

variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]

theorem plus_separated : Function.Injective (fun e => -plus (coords K) e) := by
  intro a b h
  exact (plus_lifted K).2 (congrArg (· ^ 2) (neg_injective h))

def zeroSystem (d m : ℤ) :=
  system (plus (coords K)) (phi (coords K)) 0 (p d m).toNat (u d m) 0 (remainder d m).toNat

theorem zero_dimension {d m : ℤ} (a : Strip d m) (hh : h d m = 0) :
    finrank K (zeroSystem K d m) ≤ (χ d m).toNat := by
  have e : u d m = -((x d m).toNat : ℤ) := by
    rw [u,hh,zero_sub,Int.toNat_of_nonneg a.x_nonneg]
  rw [zeroSystem,e,(shortEquiv _ _ _ _ (plus_separated K)).finrank_eq]
  have hp : 0 ≤ p d m := by
    have b := (divisions d m).2.2.2.2.2.2.1
    have c := a.r₂_pos
    omega
  rw [show (p d m).toNat+1 = (p d m+1).toNat by omega]
  exact short_sample K a hh

end
end EPI.Roster.Rect
