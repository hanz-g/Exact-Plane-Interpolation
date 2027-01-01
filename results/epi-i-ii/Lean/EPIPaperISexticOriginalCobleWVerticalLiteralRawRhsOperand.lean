import EPIPaperISexticOriginalCobleWVerticalRawEqualityRhs

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Literal
open EPIPaperISexticProj EPIPaperISexticProj.E0AlgebraicSpecialization OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory BiranII Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSignedProjPulledFrames EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev P (a : Ax.{u}) (j : Fin 2) : Cell.{u} := (a,ULift.up j)
private abbrev E (a : Ax.{u}) (j k : Fin 2) := C K v p_z (P a j) ⊓ C K v p_z (P a k)
private abbrev PD (p : Cell.{u}) := OriginalCobleWNativePhysicalCellFrameData K v p_z d p

/-! Exact independently defined literal raw operand, with the fixed actual
Hom carrier. No composite equality is elaborated here. -/
set_option maxRecDepth 1600 in
def literalOriginalVerticalRawRhsOperand
    (a : Ax.{u}) (j k : Fin 2)
    (A₀ : PD K v p_z d (P a j)) (A₁ : PD K v p_z d (P a k))
    (T : (W K v).Opens) (l₀ : T≤A₀.physical) (l₁ : T≤A₁.physical) : O T.toScheme ⟶ (B K v d).restrict T.ι :=
  let hS : T≤E K v p_z a j k := le_inf (l₀.trans A₀.inCell) (l₁.trans A₁.inCell)
  let r : Γ(T.toScheme,⊤) := ((W K v).homOfLE hS).appTop
    (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down j k ^ (d/6)) : Γ((E K v p_z a j k).toScheme,⊤))
  let f₀ : O T.toScheme ≅ (B K v d).restrict T.ι :=
    restrictNativeFrame (B K v d) (homOfLE l₀)
      (originalCobleWNativePhysicalCellFrame K v p_z d (P a j) A₀)
  (O T.toScheme).globalSectionsSmul r ≫ f₀.hom

end EPIPaperISexticProj.E0AlgebraicSpecialization.Literal
