import EPIPaperICommonSymmetricSaturatedEvaluate

/-! Evaluate the restriction in another affine frame and specialize to the residue field -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open CategoryTheory
variable {A B : Type u} [CommRing A] [CommRing B] {m : ℕ}
variable {V : ModuleCat.{u} A} {W : ModuleCat.{u} B}
open scoped Polynomial

variable {R : Type v} [CommRing R] {φ : A →+* B}
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)


theorem form_compose (g : B →+* R) (p : A →+* B) (t x : R) (v : Fin (m+1) → A) :
    form g t x (p ∘ v) = form (g.comp p) t x v := rfl

theorem form_push (g : B →+* R) (p : A →+* B) (t x : B) (v : Fin (m+1) → A) :
    g (form p t x v) = form (g.comp p) (g t) (g x) v := by
  simp only [form,map_sum,map_mul,map_pow,RingHom.comp_apply]

variable [Algebra B R]
theorem substPair_transport (u : V →ₛₗ[φ] W) (b : Module.Basis Bool A V)
    (c : Module.Basis Bool B W) (t x : R)
    (v : Fin (m+1) → A) (w : Fin (m+1) → B)
    (r : homogeneousSubmoduleMapₛₗ u m (write b m v) = write c m w) :
    form (algebraMap B R) t x w =
      form ((algebraMap B R).comp φ)
        (substPair c t x (SymmetricAlgebra.ι B W (u (b false))))
        (substPair c t x (SymmetricAlgebra.ι B W (u (b true)))) v := by
  rw [← substPair_value,← r,map_val]
  simp only [form,map_sum,map_mul,map_pow,AlgHom.commutes,RingHom.comp_apply,Function.comp_apply]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
