import EPIPaperICommonSymmetricWrite

/-! Restriction of the binary form along a semilinear map. The quotient coordinate can be a nonunit at an exceptional divisor. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v
variable {A B : Type u} [CommRing A] [CommRing B] {m : ℕ}
variable {V : Type v} [AddCommGroup V] [Module A V]

open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
variable {W : Type v} [AddCommGroup W] [Module B W] {φ : A →+* B}

theorem map_val (j : V →ₛₗ[φ] W) (b : Module.Basis Bool A V) (v : Fin (m+1) → A) :
    (homogeneousSubmoduleMapₛₗ j m (write b m v)).val =
    form (algebraMap B (SymmetricAlgebra B W)) (SymmetricAlgebra.ι B W (j (b false)))
      (SymmetricAlgebra.ι B W (j (b true))) (φ ∘ v) := by
  change (SymmetricAlgebra.mapₛₗ j) (write b m v).val = _
  simp only [write_val,form,map_sum,map_mul,map_pow,SymmetricAlgebra.mapₛₗ_algebraMap,
    SymmetricAlgebra.mapₛₗ_ι,Function.comp_apply]

theorem transfer (j : V →ₛₗ[φ] W) (b : Module.Basis Bool A V) (d : Module.Basis Bool B W)
    (c z : B) (h : j (b false) = d false) (k : j (b true) = c • d true + z • d false)
    (v : Fin (m+1) → A) :
    homogeneousSubmoduleMapₛₗ j m (write b m v) = write d m (shift c z (φ ∘ v)) := by
  apply Subtype.ext
  rw [map_val,h,k,map_add,map_smul,map_smul,Algebra.smul_def,Algebra.smul_def,
    mul_comm (algebraMap B (SymmetricAlgebra B W) z),form_change,write_val]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
