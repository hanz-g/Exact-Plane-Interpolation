import EPIPaperISexticOriginalCobleWHorizontalTypedLeftReadback
import AuditEPIPaperISexticOriginalCobleWActualHorizontalLiteralTypedDataLiteral

/-! Freeze only one exact morphism operand of the original physical H raw equality, avoiding joint dependent elaboration. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPIPaperISexticProj.E0AlgebraicSpecialization OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Scheme.Modules BiranII
open EPIPaperI.CobleSecondBlowupChart
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open EPIPaperISexticProj.E0AlgebraicSpecialization.HorizontalLiteralTyped
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u w
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev D (p : Cell.{u}) := OriginalCobleWNativePhysicalCellFrameData K v p_z d p
private abbrev l₀ (a : Ax.{u}) : Cell.{u} := (ULift.up 1,a)
private abbrev l₁ (a : Ax.{u}) : Cell.{u} := (ULift.up 0,a)
private abbrev E (a : Ax.{u}) := C K v p_z (l₀ a) ⊓ C K v p_z (l₁ a)
private abbrev R {a : Ax.{u}} (A₀ : D K v p_z d (l₀ a)) (A₁ : D K v p_z d (l₁ a))
    (x : W K v) (G : (OriginalCobleActualStrictTransform K).Opens) :=
  OriginalCobleWPhysicalFramePointRefinement K v p_z d A₀ A₁ x G

set_option maxRecDepth 1600 in
def originalHorizontalRawEqualityRhs
    (a : Ax.{u}) (A₀ : D K v p_z d (l₀ a)) (A₁ : D K v p_z d (l₁ a))
    (x : W K v) (G : (OriginalCobleActualStrictTransform K).Opens)
    (T : R K v p_z d A₀ A₁ x G) : O T.physical.toScheme ⟶ (B K v d).restrict T.physical.ι :=
  let hS : T.physical≤E K v p_z a := le_inf (T.in₀.trans A₀.inCell) (T.in₁.trans A₁.inCell)
  let r : Γ(T.physical.toScheme,⊤) := ((W K v).homOfLE hS).appTop
    (↑(originalCobleWNamedBidegreeModelHorizontalUnit K v p_z 1 0 a.down ^
      (6*(d : ℤ)-38*((d/6 : ℕ) : ℤ))) : Γ((E K v p_z a).toScheme,⊤))
  let f₀ : O T.physical.toScheme ≅ (B K v d).restrict T.physical.ι :=
    restrictNativeFrame (B K v d) (homOfLE T.in₀)
      (originalCobleWNativePhysicalCellFrame K v p_z d (l₀ a) A₀)
  (O T.physical.toScheme).globalSectionsSmul r ≫ f₀.hom

set_option maxRecDepth 1600 in
theorem original_Coble_W_horizontal_raw_rhs_reads_typed_operand
    (a : Ax.{u}) (A₀ : D K v p_z d (l₀ a)) (A₁ : D K v p_z d (l₁ a))
    (x : W K v) (G : (OriginalCobleActualStrictTransform K).Opens)
    (T : R K v p_z d A₀ A₁ x G) :
    originalHorizontalRawEqualityRhs K v p_z d a A₀ A₁ x G T = (O T.physical.toScheme).globalSectionsSmul
      (originalHorizontalLiteralNativeScalar K v p_z d a A₀ A₁ x G T) ≫
      (originalHorizontalLiteralNativeLeft K v p_z d a A₀ A₁ x G T).hom := by
  let U := T.physical
  let M := B K v d
  let f₀ : O U.toScheme ≅ M.restrict U.ι :=
    restrictNativeFrame M (homOfLE T.in₀)
      (originalCobleWNativePhysicalCellFrame K v p_z d (l₀ a) A₀)
  let e₀ := originalHorizontalLiteralNativeLeft K v p_z d a A₀ A₁ x G T
  let hS : U≤E K v p_z a := le_inf (T.in₀.trans A₀.inCell) (T.in₁.trans A₁.inCell)
  let s : Γ(U.toScheme,⊤) := ((W K v).homOfLE hS).appTop
    (↑(originalCobleWNamedBidegreeModelHorizontalUnit K v p_z 1 0 a.down ^
      (6*(d : ℤ)-38*((d/6 : ℕ) : ℤ))) : Γ((E K v p_z a).toScheme,⊤))
  let r := originalHorizontalLiteralNativeScalar K v p_z d a A₀ A₁ x G T
  have hs : r=s :=
    HorizontalLiteralTyped.Literal.literal_actual_H_scalar_exponent_readback K v p_z d a A₀ A₁ x G T
  have he : e₀=f₀ := original_Coble_W_horizontal_typed_left_frame_readback K v p_z d a A₀ A₁ x G T
  exact (congrArg (fun z : Γ(U.toScheme,⊤) => (O U.toScheme).globalSectionsSmul z ≫ f₀.hom)
    hs.symm).trans (congrArg (fun f : O U.toScheme ≅ M.restrict U.ι =>
      (O U.toScheme).globalSectionsSmul r ≫ f.hom) he.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
