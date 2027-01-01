import EPIPaperICommonEulerGraded

/-! For a framed line the quotient by its identity inclusion is zero on sections. The frame is its singleton basis. -/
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


open EPI.Incidence.Coble.CurveEuler

open CategoryTheory.Limits
open scoped ZeroObject
variable {M L : InvertibleSheaf X}

def LineFrame.basis (e : LineFrame V U) :
    Module.Basis Unit Γ(X,U) ((sectionsFunctor U).obj V) :=
  (Module.Basis.singleton Unit Γ(X,U)).map e.synthesis

theorem LineFrame.generator (e : LineFrame V U) : e.basis () = e.section₀ := by
  erw [basis,Module.Basis.map_apply,Module.Basis.singleton_apply]
  exact one_smul _ _

theorem LineFrame.trivial_kernel (e : LineFrame V U) :
    LinearMap.ker ((sectionsFunctor U).map (0 : V ⟶ (0 : X.Modules))).hom =
      Submodule.span Γ(X,U) {e.basis ()} := by
  rw [Functor.map_zero,ModuleCat.hom_zero,LinearMap.ker_zero,LineFrame.generator]
  refine le_antisymm (fun x _ => ?_) le_top
  obtain ⟨v,rfl⟩ := e.synthesis.surjective x
  exact Submodule.mem_span_singleton.mpr ⟨v,rfl⟩

theorem zero_onto (V : X.Modules) (U : X.Opens) :
    Function.Surjective ((sectionsFunctor U).map (0 : V ⟶ (0 : X.Modules))).hom := by
  have h := ModuleCat.isZero_iff_subsingleton.mp
    ((sectionsFunctor U).map_isZero (isZero_zero X.Modules))
  exact fun x => ⟨0,Subsingleton.elim _ _⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
