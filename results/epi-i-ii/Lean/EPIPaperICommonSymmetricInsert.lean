import EPIPaperICommonSymmetricExact

/-! Multiplication by the distinguished section extends the binary coefficient list by zero. No local division by a parameter is used. -/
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

def unite (V : X.Modules) (m : ℕ) (T : X.Modules) :
    symPow V m ⊗ T ≅ (symPow V m ⊗ 𝟙_ X.Modules) ⊗ T :=
  (tensorRight T).mapIso (ρ_ (symPow V m)).symm

def insert (j : 𝟙_ X.Modules ⟶ V) (m : ℕ) (T : X.Modules) :
    symPow V m ⊗ T ⟶ symPow V (m+1) ⊗ T :=
  (unite V m T).hom ≫ mult j m T

theorem unit_mul (h : IsAffineOpen U) {b : Pair V U} (d : Adapted j q (unitFrame U) b)
    (x : ((sectionsFunctor U).obj V).symmetricPower m) :
    (actual_native_symmetric_line_sheaf_mul j m).app U
      ((ρ_ (symPow V m)).inv.app U ((V.symmetricPowerSectionsIso h m).hom x)) =
        (V.symmetricPowerSectionsIso h (m+1)).hom (actual_native_symmetric_line_mul b false m x) := by
  let A := (sectionsFunctor U).obj V
  let e := (unitFrame U).section₀
  let y := (ModuleCat.symmetricPower.iso₁ A).inv (j.app U e)
  have p := rightUnitor_inv_app_eq_tmulRight (symPow V m) (U:=U)
    (show Γ(symPow V m,U) from (V.symmetricPowerSectionsIso h m).hom x)
  refine (congrArg ((actual_native_symmetric_line_sheaf_mul j m).app U) p).trans
    ((actual_native_symmetric_line_sheaf_mul_affine j h m e x).trans
      (congrArg (V.symmetricPowerSectionsIso h (m+1)).hom ?_))
  apply Subtype.ext
  exact (ModuleCat.symmetricPower.coe_mul_tmul A x y).trans
    ((congrArg (fun z => x.val * z)
      ((ModuleCat.symmetricPower.coe_iso₁_inv_apply A (j.app U e)).trans
        (congrArg (SymmetricAlgebra.ι Γ(X,U) A) d.includes))).trans
      (actual_native_symmetric_line_mul_coe b false m x).symm)

theorem insert_at (h : IsAffineOpen U) {b : Pair V U} (d : Adapted j q (unitFrame U) b)
    (l : LineFrame T U) (x : Fin (m+1) → Γ(X,U)) :
    (insert j m T).app U (frame V h l m (write b m x)) =
      frame V h l (m+1) (write b (m+1) (appendZero x)) := by
  change ((actual_native_symmetric_line_sheaf_mul j m) ▷ T).app U
    (((ρ_ (symPow V m)).inv ▷ T).app U _) = _
  rw [frame_eq,frame_eq,whiskerRight_app_tmulRight,whiskerRight_app_tmulRight,
    unit_mul h d,multiply]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
