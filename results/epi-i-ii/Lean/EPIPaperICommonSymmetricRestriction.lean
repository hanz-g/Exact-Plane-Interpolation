import EPIPaperICommonSymmetricAffineFrame

/-! Read the actual restriction of the homogeneous section on every smaller affine open. -/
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
variable {X : Scheme.{u}} {D V W T : X.Modules} [V.IsQuasicoherent] [W.IsQuasicoherent]
variable {U O : X.Opens} {m : ℕ}

abbrev baseMap (f : O ⟶ U) : Γ(X,U) →+* Γ(X,O) := (X.presheaf.map f.op).hom

abbrev shrink (V : X.Modules) (f : O ⟶ U) :
    (sectionsFunctor U).obj V →ₛₗ[baseMap f] (sectionsFunctor O).obj V :=
  (ModuleCat.semilinearMapAddEquiv (baseMap f) _ _).symm (V.val.map f.op)

def LineFrame.restrict (e : LineFrame T U) (f : O ⟶ U) : LineFrame T O where
  section₀ := T.presheaf.map f.op e.section₀
  frame Z j := by
    have a := e.frame Z (j ≫ f)
    simp only [op_comp,Functor.map_comp,ConcreteCategory.comp_apply] at a
    exact a

open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)

omit [V.IsQuasicoherent] in
theorem symmetric_restrict (f : O ⟶ U) (m : ℕ)
    (x : ((sectionsFunctor U).obj V).symmetricPower m) :
    ((PresheafOfModulesOfCommRing.symmetricPower m).obj V.val).map f.op x =
      homogeneousSubmoduleMapₛₗ (shrink V f) m x := by
  apply Subtype.ext
  exact PresheafOfModulesOfCommRing.coe_symmetricPower_obj_map_apply m V.val f.op x

theorem restrict_frame (f : O ⟶ U) (h : IsAffineOpen U) (k : IsAffineOpen O)
    (e : LineFrame T U) (m : ℕ) (x : ((sectionsFunctor U).obj V).symmetricPower m) :
    (symPow V m ⊗ T).presheaf.map f.op (frame V h e m x) =
      frame V k (e.restrict f) m (homogeneousSubmoduleMapₛₗ (shrink V f) m x) := by
  rw [frame_eq,map_tmulRight,frame_eq,← symmetric_restrict]
  exact congrArg (fun z : Γ(symPow V m,O) =>
    tmulRight (symPow V m) (L:=T) (U:=O) (e.restrict f).section₀ z)
      (V.symmetricPowerSectionsIso_hom_restrict h k f m x)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
