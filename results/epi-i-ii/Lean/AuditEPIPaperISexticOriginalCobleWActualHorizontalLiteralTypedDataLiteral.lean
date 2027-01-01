import EPIPaperISexticOriginalCobleWActualHorizontalLiteralTypedData
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.HorizontalLiteralTyped.Literal
open EPIPaperISexticProj.E0AlgebraicSpecialization.HorizontalLiteralTyped
open EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory BiranII
open AlgebraicGeometry.Scheme.Modules EPIPaperI.CobleSecondBlowupChart
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev e := originalCobleDVRSecondAxisNativeToBinary K v
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev D (p : Cell.{u}) := OriginalCobleWNativePhysicalCellFrameData K v p_z d p
private abbrev l₀ (a : Ax.{u}) : Cell.{u} := (ULift.up 1,a)
private abbrev l₁ (a : Ax.{u}) : Cell.{u} := (ULift.up 0,a)
private abbrev E (a : Ax.{u}) := C K v p_z (l₀ a)⊓C K v p_z (l₁ a)
private abbrev R {a : Ax.{u}} (A₀ : D K v p_z d (l₀ a)) (A₁ : D K v p_z d (l₁ a))
    (x : W K v) (G : (OriginalCobleActualStrictTransform K).Opens) :=
  OriginalCobleWPhysicalFramePointRefinement K v p_z d A₀ A₁ x G


set_option maxRecDepth 1600 in
theorem literal_actual_H_scalar_exponent_readback
    (a : Ax.{u}) (A₀ : D K v p_z d (l₀ a)) (A₁ : D K v p_z d (l₁ a))
    (x : W K v) (G : (OriginalCobleActualStrictTransform K).Opens)
    (S : R K v p_z d A₀ A₁ x G) :
    originalHorizontalLiteralNativeScalar K v p_z d a A₀ A₁ x G S =
    ((W K v).homOfLE (le_inf (S.in₀.trans A₀.inCell) (S.in₁.trans A₁.inCell))).appTop
      (↑(originalCobleWNamedBidegreeModelHorizontalUnit K v p_z 1 0 a.down ^
        (6*(d : ℤ)-38*((d/6 : ℕ) : ℤ))) : Γ((E K v p_z a).toScheme,⊤)) := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization.HorizontalLiteralTyped.Literal
