import EPIPaperICommonSymmetricSaturatedExact

/-! Multiply by the line in a frame adapted at P. Keep the associator of the two twists explicit -/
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
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {D M L : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]


open TauCeti.AlgebraicGeometry.Scheme.Modules

def satInsert (j : D.obj ⟶ V) (m : ℕ) (T : X.Modules) :
    symPow V m ⊗ (D.obj ⊗ T) ⟶ symPow V (m+1) ⊗ T :=
  (α_ (symPow V m) D.obj T).inv ≫ satMult j m T

theorem sat_mul (h : IsAffineOpen U) {b : Pair V U} {e : LineFrame D.obj U}
    (d : j.app U e.section₀ = b false)
    (x : ((sectionsFunctor U).obj V).symmetricPower m) :
    (actual_native_symmetric_line_sheaf_mul j m).app U
      (tmulRight (symPow V m) (L:=D.obj) (U:=U) e.section₀
        ((V.symmetricPowerSectionsIso h m).hom x)) =
      (V.symmetricPowerSectionsIso h (m+1)).hom (actual_native_symmetric_line_mul b false m x) := by
  let A := (sectionsFunctor U).obj V
  let y := (ModuleCat.symmetricPower.iso₁ A).inv (j.app U e.section₀)
  refine (actual_native_symmetric_line_sheaf_mul_affine j h m e.section₀ x).trans
    (congrArg (V.symmetricPowerSectionsIso h (m+1)).hom ?_)
  apply Subtype.ext
  exact (ModuleCat.symmetricPower.coe_mul_tmul A x y).trans
    ((congrArg (fun z => x.val * z)
      ((ModuleCat.symmetricPower.coe_iso₁_inv_apply A (j.app U e.section₀)).trans
        (congrArg (SymmetricAlgebra.ι Γ(X,U) A) d))).trans
      (actual_native_symmetric_line_mul_coe b false m x).symm)

theorem sat_apply (j : D.obj ⟶ V) (h : IsAffineOpen U) (e : LineFrame D.obj U)
    (l : LineFrame T U) (x : ((sectionsFunctor U).obj V).symmetricPower m) :
    (satInsert j m T).app U (frame V h (Lift.together e l) m x) =
      tmulRight (symPow V (m+1)) (L:=T) (U:=U) l.section₀
        ((actual_native_symmetric_line_sheaf_mul j m).app U
          (tmulRight (symPow V m) (L:=D.obj) (U:=U) e.section₀
            ((V.symmetricPowerSectionsIso h m).hom x))) := by
  rw [satInsert,Hom.comp_app,ConcreteCategory.comp_apply,frame_eq]
  change (satMult j m T).app U ((α_ (symPow V m) D.obj T).inv.app U
    (tmulRight _ (tmulRight D.obj (U:=U) (L:=T) l.section₀ e.section₀) _)) = _
  rw [← associator_hom_app_tmulRight,← ConcreteCategory.comp_apply,← Hom.comp_app,
    ← ConcreteCategory.comp_apply,← Hom.comp_app,Iso.hom_inv_id_assoc,satMult,whiskerRight_app_tmulRight]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
