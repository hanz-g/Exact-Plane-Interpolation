import EPIPaperICommonSymmetricQuotient
import EPIPaperICommonSymmetricTransition

/-! A basis-independent test for zero under projection in a finite slope chart -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open CategoryTheory
variable {A B : Type u} [CommRing A] [CommRing B] {m : ℕ}
variable {V W : ModuleCat.{u} A}
open scoped Polynomial


theorem slope_eval_form (φ : A →+* B) (t r : B) (v : Fin (m+1) → A) :
    form φ t (r * t) v = form φ 1 r v * t ^ m := by
  simp only [form,one_pow,mul_one,mul_pow,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc (r ^ _),← pow_add,Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt),mul_assoc]

theorem slope_map_form (φ : A →+* B) (r : A) (v : Fin (m+1) → A) :
    form φ 1 (φ r) v = φ (form (.id A) 1 r v) := by
  simp only [form,map_sum,map_pow,map_mul,RingHom.id_apply,map_one]

theorem slope_zero (b : Module.Basis Bool A V) (q : V ⟶ W) (r : A)
    (h : q (b true) = r • q (b false)) (v : Fin (m+1) → A)
    (d : form (.id A) 1 r v = 0) :
    ModuleCat.symmetricPower.map q m (write b m v) = 0 := by
  apply Subtype.ext
  rw [ModuleCat.symmetricPower.coe_map_apply_eq_mapₛₗ]
  have e := map_val q.hom b v
  change SymmetricAlgebra.mapₛₗ q.hom _ =
    form _ (SymmetricAlgebra.ι A W (q (b false))) (SymmetricAlgebra.ι A W (q (b true))) v at e
  rw [e,h,map_smul,Algebra.smul_def,slope_eval_form,slope_map_form,d,map_zero,zero_mul]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
