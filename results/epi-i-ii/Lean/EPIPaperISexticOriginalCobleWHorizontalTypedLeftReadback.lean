import EPIPaperISexticOriginalCobleWActualHorizontalLiteralTypedData
noncomputable section
namespace EPI.ActualNativeTypedFrame
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
theorem native_frame_transition_replace_iso {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (e₀ e₁ f₀ f₁ : O U.toScheme ≅ M.restrict U.ι)
    (r s : Γ(U.toScheme,⊤))
    (h₀ : e₀=f₀) (h₁ : e₁=f₁) (hs : r=s)
    (h : f₁.hom = (O U.toScheme).globalSectionsSmul s ≫ f₀.hom) :
    e₁.hom = (O U.toScheme).globalSectionsSmul r ≫ e₀.hom := by
  subst f₀
  subst f₁
  subst s
  exact h
end EPI.ActualNativeTypedFrame

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPIPaperISexticProj.E0AlgebraicSpecialization OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory BiranII
open AlgebraicGeometry.Scheme.Modules EPIPaperI.CobleSecondBlowupChart
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u w
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev M := originalCobleDVRSecondExtendingAmbient K v d (d/6)
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev e := originalCobleDVRSecondAxisNativeToBinary K v
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev D (p : Cell.{u}) := OriginalCobleWNativePhysicalCellFrameData K v p_z d p
private abbrev l₀ (a : Ax.{u}) : Cell.{u} := (ULift.up 1,a)
private abbrev l₁ (a : Ax.{u}) : Cell.{u} := (ULift.up 0,a)
private abbrev E (a : Ax.{u}) := C K v p_z (l₀ a)⊓C K v p_z (l₁ a)
private abbrev L {U V : (F K v).affineOpens} (h : V≤U)
    (r : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V))
    (hs : (originalCobleDVRSecondAffineRestriction K v h) r.val=s.val) :=
  original_Coble_DVR_second_global_principal_open_restriction_le K v h r s hs
private abbrev R {a : Ax.{u}} (A₀ : D K v p_z d (l₀ a)) (A₁ : D K v p_z d (l₁ a))
    (x : W K v) (G : (OriginalCobleActualStrictTransform K).Opens) :=
  OriginalCobleWPhysicalFramePointRefinement K v p_z d A₀ A₁ x G


open EPIPaperISexticProj.E0AlgebraicSpecialization.HorizontalLiteralTyped

theorem original_Coble_W_horizontal_typed_left_frame_readback (a : Ax.{u}) (A₀ : D K v p_z d (l₀ a)) (A₁ : D K v p_z d (l₁ a))
    (x : W K v) (G : (OriginalCobleActualStrictTransform K).Opens)
    (T : R K v p_z d A₀ A₁ x G) :
    originalHorizontalLiteralNativeLeft K v p_z d a A₀ A₁ x G T =
      restrictNativeFrame (B K v d) (homOfLE T.in₀)
        (originalCobleWNativePhysicalCellFrame K v p_z d (l₀ a) A₀) := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
