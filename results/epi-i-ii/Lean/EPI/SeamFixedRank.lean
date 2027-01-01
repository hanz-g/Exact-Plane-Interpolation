import EPI.SeamKernelExact

/-! After allowing all polynomial representatives and all auxiliary variables, the fixed-configuration map has exactly eleven missing rows. Its actual dimensions are 2564 to 1222 with rank 1211. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

variable {T : Type*} [CommRing T] {u w : Fin (m+1) → A} {c : A}

variable {W R' : Fin (m+1) → R K}

variable {w r g₀ g₁ : Levels → R K}

variable {w' r' : Levels → R K} {z z' : Fin 11 → K}

open EPIShared.ActualAtSitesMatrix
variable {ι : Type*} {l : ι → ℕ}

variable {ξ η : Aux K}

variable {y : Fixed v}

variable [CharZero K] [IsAlgClosed K]

theorem layers_rank (e : FieldOfDefinition →+* K) (d : ℕ) :
    finrank K (Layers (site (point e)) d) = 1353+264*d := by
  rw [finrank_pi_fintype]
  have l (i : Fin 11) :
      finrank K (sections (site (point e)) (layer (i.val+d) 0)) = 24*(i.val+d)+3 := by
    rw [← h0_eq (layer_nonneg ..),dimension]
  simp_rw [l,mul_add,add_right_comm (24*_ : ℕ) (24*d) 3]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    show (∑ i : Fin 11, (24*i.val+3)) = 1353 by decide +kernel]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem output_rank (K : Type*) [Field K] :
    finrank K (Aux K) = 946 ∧ finrank K (Outputs K) = 1222 := by
  have h := block_gap K
  have b : finrank K (Aux K) = 946 := by rw [finrank_pi,card_row];decide +kernel
  rw [b] at h
  exact ⟨b,h⟩

theorem fixed_size (e : FieldOfDefinition →+* K) :
    finrank K (Fixed (site (point e))) = 2564 := by
  rw [finrank_prod,finrank_prod,finrank_self,layers_rank,(output_rank K).1]

theorem fixed_kernel (e : FieldOfDefinition →+* K)
    (z : Equation (point e) F) (u : Aligned (point e) f) :
    finrank K (LinearMap.ker (fixedMap (site (point e)) (affine F) f)) = 1353 := by
  have h := congrArg (fun S : Submodule K (Fin 11 → R K) => finrank K S)
    (projection_eq e z u)
  rw [LinearMap.finrank_range_of_inj (projection_injective (node e z) u),
    LinearMap.finrank_range_of_inj (times_injective _ (affine_sextic e z).1.nz),
    layers_rank] at h
  exact h

theorem fixed_rank (e : FieldOfDefinition →+* K)
    (z : Equation (point e) F) (u : Aligned (point e) f) :
    finrank K (LinearMap.range (fixedMap (site (point e)) (affine F) f)) = 1211 := by
  have l := (fixedMap (site (point e)) (affine F) f).finrank_range_add_finrank_ker
  rw [fixed_kernel e z u,fixed_size] at l
  omega

theorem fixed_cokernel (e : FieldOfDefinition →+* K)
    (z : Equation (point e) F) (u : Aligned (point e) f) :
    finrank K (Outputs K ⧸ LinearMap.range (fixedMap (site (point e)) (affine F) f)) = 11 := by
  have h := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (fixedMap (site (point e)) (affine F) f))
  rw [fixed_rank e z u,(output_rank K).2] at h
  exact Nat.add_right_cancel (show _ = 11 + 1211 from h)

end
end EPI.Incidence.Coble.Seam
