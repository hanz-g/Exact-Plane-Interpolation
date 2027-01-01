import EPIPaperICommonSymmetricFlag

/-! Divide by the distinguished line in the actual symmetric algebra. Every quotient-degree order stays unchanged. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v
variable {A B : Type u} [CommRing A] [CommRing B] {m : ℕ}

open CategoryTheory EPI.NativeSymmetricLineQuotient EPI.NativeSymmetricLineFilteredDivision
variable {V W : ModuleCat.{u} A}

theorem division (b : Module.Basis Bool A V) (q : V ⟶ W)
    (hq : Function.Surjective q.hom) (hk : LinearMap.ker q.hom = Submodule.span A {b false})
    (J : Ideal A) (u : ℕ → ℕ) (z : V.symmetricPower (m+1)) :
    ((ModuleCat.symmetricPower.map q (m+1)) z = 0 ∧ (write b (m+1)).symm z ∈ flag J u (m+1)) ↔
    ∃! x : V.symmetricPower m, actual_native_symmetric_line_mul b false m x = z ∧
      (write b m).symm x ∈ flag J u m := by
  have k := actual_native_symmetric_line_filtered_quotient_division b false q hq hk J
    (fun i => u (m+1-i)) m z
  simp only [Nat.add_sub_add_right] at k
  simp only [flag_iff]
  exact k

theorem form_append {R : Type*} [CommRing R] (φ : A →+* R) (t x : R)
    (v : Fin (m+1) → A) :
    form φ t x (appendZero v) = form φ t x v * t := by
  rw [form,Fin.sum_univ_castSucc,form,Finset.sum_mul]
  simp only [appendZero,Fin.snoc_castSucc,Fin.val_castSucc,Fin.snoc_last,map_zero,
    zero_mul,add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show m+1-i.val = m-i.val+1 by omega,pow_succ,mul_assoc,mul_assoc]

theorem multiply (b : Module.Basis Bool A V) (v : Fin (m+1) → A) :
    actual_native_symmetric_line_mul b false m (write b m v) =
      write b (m+1) (appendZero v) := by
  apply Subtype.ext
  rw [actual_native_symmetric_line_mul_coe,write_val,write_val,form_append]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
