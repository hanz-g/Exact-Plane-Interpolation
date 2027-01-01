import EPIPaperICommonSymmetricReadImage

/-! The last coefficient is obtained by evaluating the restricted quotient tensor in the frame of the quotient line. The computation includes symmetric degree zero. -/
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

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

variable {C A : Chart j q T} {P : X.Opens}

def evalFrame (w : LineFrame W U) :
    SymmetricAlgebra Γ(X,U) ((sectionsFunctor U).obj W) →ₐ[Γ(X,U)] Γ(X,U) :=
  SymmetricAlgebra.lift w.synthesis.symm.toLinearMap

theorem evalFrame_one (w : LineFrame W U) :
    evalFrame w (SymmetricAlgebra.ι Γ(X,U) ((sectionsFunctor U).obj W) w.section₀) = 1 := by
  refine (SymmetricAlgebra.lift_ι_apply w.synthesis.symm.toLinearMap w.section₀).trans ?_
  exact (LinearEquiv.symm_apply_eq w.synthesis).mpr (one_smul _ w.section₀).symm

def topRead (h : IsAffineOpen U) (w : LineFrame M.obj U) (l : LineFrame T U)
    (s : Γ(symPow M.obj m ⊗ T,⊤)) : Γ(X,U) :=
  evalFrame w ((frame M.obj h l m).symm ((symPow M.obj m ⊗ T).presheaf.map U.leTop.op s)).val

include z in
theorem read_project (C : Chart j q T) (w : LineFrame M.obj C.domain)
    (k : q.app C.domain (C.pair true) = w.section₀)
    (s : Γ(symPow V m ⊗ T,⊤)) :
    topRead C.affine w C.twist ((project q m T).app ⊤ s) =
      coords C.affine C.pair C.twist s (Fin.last m) := by
  have p : ((sectionsFunctor C.domain).map q) (C.pair false) = 0 := by
    change q.app _ _ = _
    rw [← C.good.includes]
    change (j ≫ q).app _ _ = _
    rw [z]
    rfl
  have d : ((sectionsFunctor C.domain).map q) (C.pair true) = w.section₀ := k
  unfold topRead
  rw [project_at C.affine C.pair C.twist s,LinearEquiv.symm_apply_apply,quotient _ _ p,
    d,map_mul,map_pow,evalFrame_one,one_pow,mul_one,AlgHom.commutes]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
