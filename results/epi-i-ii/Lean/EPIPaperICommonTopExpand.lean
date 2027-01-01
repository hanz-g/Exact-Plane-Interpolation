import EPIPaperICommonOneCoordinate

/-! Every local section is its top scalar times a local generator. In particular divisibility of the top scalar is intrinsic. -/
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


theorem top_expand (w : LineFrame M.obj U) (h : IsAffineOpen U) (l : LineFrame L.obj U)
    (x : Γ(symPow M.obj m ⊗ L.obj,U)) :
    ∃ y : Γ(symPow M.obj m ⊗ L.obj,U), x = topCoord w h l m x • y := by
  let A := (sectionsFunctor U).obj M.obj
  let b := SymmetricAlgebra.ι Γ(X,U) A w.section₀
  have p : b ^ m ∈ homogeneousSubmodule Γ(X,U) A m :=
    (LinearMap.range (SymmetricAlgebra.ι Γ(X,U) A)).pow_mem_pow ⟨_,rfl⟩ m
  let f := frame M.obj h l m
  refine ⟨f ⟨b^m,p⟩,f.symm.injective ?_⟩
  rw [_root_.map_smul,f.symm_apply_apply]
  exact Subtype.ext (single_power w.synthesis w.section₀ (one_smul _ w.section₀)
    (f.symm x).val (f.symm x).property)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
