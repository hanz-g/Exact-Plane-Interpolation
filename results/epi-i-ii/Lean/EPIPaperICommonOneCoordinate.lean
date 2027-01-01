import EPIPaperICommonGermSlowEuler

/-! On a rank-one symmetric algebra, evaluation in the inverse frame recovers the full homogeneous form. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {π : V ⟶ M.obj} {z : j ≫ π = 0}

variable {K S : Type u} [Field K] [Field S] [Algebra K S] [X.Over (Spec (.of K))]
  [V.IsQuasicoherent] {I : X.IdealSheafData} {u₀ : ℕ → ℕ}
attribute [local instance] openAlgebra


theorem single_power {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
    (e : R ≃ₗ[R] N) (s : N) (w : e 1 = s) (x : SymmetricAlgebra R N)
    (h : x ∈ homogeneousSubmodule R N m) :
    x = SymmetricAlgebra.lift e.symm.toLinearMap x • (SymmetricAlgebra.ι R N s ^ m) := by
  let f := SymmetricAlgebra.lift e.symm.toLinearMap
  let v := SymmetricAlgebra.ι R N s
  refine (LinearMap.range (SymmetricAlgebra.ι R N)).pow_induction_on_left'
    (C:=fun i y _ => y = f y • v^i) ?_ ?_ ?_ h
  · intro r
    rw [pow_zero,f.commutes,Algebra.smul_def,Algebra.algebraMap_self_apply,mul_one]
  · intro y z n _ _ a b
    rw [map_add,add_smul,← a,← b]
  · rintro _ ⟨t,rfl⟩ n y _ a
    have c : f (SymmetricAlgebra.ι R N t) = e.symm t := SymmetricAlgebra.lift_ι_apply _ _
    have d : SymmetricAlgebra.ι R N t = e.symm t • v := by
      unfold v
      rw [← _root_.map_smul,← w,← _root_.map_smul,smul_eq_mul,mul_one,e.apply_symm_apply]
    rw [map_mul,c,pow_succ',mul_smul,← mul_smul_comm,← a,← smul_mul_assoc,← d]

def topCoord (w : LineFrame M.obj U) (h : IsAffineOpen U) (l : LineFrame L.obj U) (m : ℕ) :
    Γ(symPow M.obj m ⊗ L.obj,U) →ₗ[Γ(X,U)] Γ(X,U) where
  toFun x := evalFrame w ((frame M.obj h l m).symm x).val
  map_add' := by intros; simp only [map_add,Submodule.coe_add]
  map_smul' := by intros; simp only [_root_.map_smul,Submodule.coe_smul,RingHom.id_apply]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
