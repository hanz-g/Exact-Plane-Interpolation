import BiranIITangentPair
import Mathlib.RingTheory.Derivation.Basic

/-! The intrinsic tangent submodule at a K-valued point is the full space
of K-derivations into the residue field with the specified A-action. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

def ex_deriv_equiv (p : A →ₐ[K] K) [Algebra A K]
    (hp : ∀ a, algebraMap A K a = p a) : tangent p ≃ₗ[K] Derivation K A K where
  toFun δ := Derivation.mk' δ.val (by
    intro a b
    rw [δ.property a b]
    simp only [Algebra.smul_def, hp]
    ac_rfl)
  invFun δ := ⟨δ.toLinearMap, by
    intro a b
    change δ (a * b) = δ a * p b + p a * δ b
    rw [δ.leibniz]
    simp only [Algebra.smul_def, hp]
    ac_rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end
end BiranII
