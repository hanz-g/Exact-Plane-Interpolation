import EPIPaperICommonSymmetricTransition

/-! Allow an independent rescaling of the distinguished vector on overlap, as well as an affine change of quotient lift. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v
variable {A B : Type u} [CommRing A] [CommRing B] {m : ℕ}
variable {V : Type v} [AddCommGroup V] [Module A V]

open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
variable {W : Type v} [AddCommGroup W] [Module B W] {φ : A →+* B}

theorem form_scale {R : Type*} [CommRing R] (φ : A →+* R) (t x : R) (u : A)
    (v : Fin (m+1) → A) :
    form φ (φ u * t) (φ u * x) v = form φ t x (u^m • v) := by
  simp only [form,Pi.smul_apply,smul_eq_mul,map_mul,map_pow,mul_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (φ u)^m = (φ u)^i.val * (φ u)^(m-i.val) :=
    (by rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)])
  rw [h]
  ring

theorem form_smul {R : Type*} [CommRing R] (φ : A →+* R) (t x : R) (u : A)
    (v : Fin (m+1) → A) :
    form φ t x (u • v) = φ u * form φ t x v := by
  simp only [form,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,mul_assoc]

theorem transfer_scaled (j : V →ₛₗ[φ] W) (b : Module.Basis Bool A V)
    (d : Module.Basis Bool B W) (u c z : B)
    (h : j (b false) = u • d false)
    (k : j (b true) = u • (c • d true + z • d false))
    (v : Fin (m+1) → A) :
    homogeneousSubmoduleMapₛₗ j m (write b m v) =
      write d m (u^m • shift c z (φ ∘ v)) := by
  apply Subtype.ext
  rw [map_val,h,k,map_smul,map_smul,map_add,map_smul,map_smul]
  conv_lhs => simp only [Algebra.smul_def]
  rw [mul_comm (algebraMap B (SymmetricAlgebra B W) z),write_val,form_scale,
    form_smul,form_smul,form_change]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
