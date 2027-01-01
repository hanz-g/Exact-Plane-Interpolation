import EPIPaperISexticOriginalCobleWNativePhysicalCellFrameData
import EPIPaperISexticOriginalCobleWNamedBidegreeModelOverlap

/-! Single physical frame and single ordered scalar on the SAME original
W Euler overlap. Do not elaborate a whole same-affine A₀/A₁ telescope.
The two inputs are the original native physical cells, arbitrary
common smaller open and true inclusions. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory BiranII AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSignedProjPulledFrames EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev P (a : Ax.{u}) (j : Fin 2) : Cell.{u} := (a,ULift.up j)
private abbrev E (a : Ax.{u}) (j k : Fin 2) := C K v p_z (P a j)⊓C K v p_z (P a k)
private abbrev PD (p : Cell.{u}) := OriginalCobleWNativePhysicalCellFrameData K v p_z d p

def originalVerticalLiteralNativeFrame (p : Cell.{u}) (A₀ : PD K v p_z d p)
    (T : (W K v).Opens) (l : T≤A₀.physical) :
    O T.toScheme ≅ (B K v d).restrict T.ι :=
  restrictNativeFrame (B K v d) (homOfLE l) (originalCobleWNativePhysicalCellFrame K v p_z d p A₀)

def originalVerticalLiteralNativeOrderedScalar (a : Ax.{u}) (j k : Fin 2)
    (A₀ : PD K v p_z d (P a j)) (A₁ : PD K v p_z d (P a k))
    (T : (W K v).Opens) (l₀ : T≤A₀.physical) (l₁ : T≤A₁.physical) : Γ(T.toScheme,⊤) :=
  ((W K v).homOfLE (le_inf (l₀.trans A₀.inCell) (l₁.trans A₁.inCell))).appTop
    (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down j k ^ (d/6)) :
      Γ((E K v p_z a j k).toScheme,⊤))

def originalVerticalLiteralNativeEdge (a : Ax.{u}) (j k : Fin 2)
    (A₀ : PD K v p_z d (P a j)) (A₁ : PD K v p_z d (P a k))
    (T : (W K v).Opens) (l₀ : T≤A₀.physical) (l₁ : T≤A₁.physical) : Prop :=
  (originalVerticalLiteralNativeFrame K v p_z d (P a k) A₁ T l₁).hom =
    (O T.toScheme).globalSectionsSmul (originalVerticalLiteralNativeOrderedScalar K v p_z d a j k A₀ A₁ T l₀ l₁) ≫
      (originalVerticalLiteralNativeFrame K v p_z d (P a j) A₀ T l₀).hom

theorem original_Coble_W_vertical_typed_frame_readback (p : Cell.{u}) (A₀ : PD K v p_z d p)
    (T : (W K v).Opens) (l : T≤A₀.physical) :
    originalVerticalLiteralNativeFrame K v p_z d p A₀ T l =
      restrictNativeFrame (B K v d) (homOfLE l) (originalCobleWNativePhysicalCellFrame K v p_z d p A₀) := rfl

theorem original_Coble_W_vertical_typed_ordered_scalar_readback (a : Ax.{u}) (j k : Fin 2)
    (A₀ : PD K v p_z d (P a j)) (A₁ : PD K v p_z d (P a k))
    (T : (W K v).Opens) (l₀ : T≤A₀.physical) (l₁ : T≤A₁.physical) :
    originalVerticalLiteralNativeOrderedScalar K v p_z d a j k A₀ A₁ T l₀ l₁ =
      ((W K v).homOfLE (le_inf (l₀.trans A₀.inCell) (l₁.trans A₁.inCell))).appTop
    (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down j k ^ (d/6)) :
      Γ((E K v p_z a j k).toScheme,⊤)) := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
