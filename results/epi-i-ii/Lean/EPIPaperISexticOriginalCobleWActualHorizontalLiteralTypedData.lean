import EPIPaperISexticOriginalCobleWActualHorizontalNativePhysicalFrames
import EPIPaperISexticOriginalCobleWPhysicalFramePointRefinement
import EPIPaperISexticOriginalCobleWNativePhysicalCellFrameRestriction
import EPIPaperISexticOriginalCobleDVRSecondWNativeTargetCrossAffineFrame
import EPIPaperISexticOriginalCobleDVRSecondPhysicalPrincipalContainments

/-! Actual Z to X horizontal transition after the genuine
cross-first-affine refinement of two original physical cell frames.
The same actual named model unit is read on that physical refinement;
raw ambient choices cancel exactly as in the strict same-cell proof. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.HorizontalLiteralTyped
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

/-! The three genuine typed quantities of the original H literal.
They are elaborated independently, before any comparison with the
held theorem proof. No altered source, target, scalar or hypothesis. -/
set_option maxRecDepth 1600 in
def originalHorizontalLiteralNativeLeft
    (a : Ax.{u}) (A₀ : D K v p_z d (l₀ a)) (A₁ : D K v p_z d (l₁ a))
    (x : W K v) (G : (OriginalCobleActualStrictTransform K).Opens)
    (S : R K v p_z d A₀ A₁ x G) :
    O S.physical.toScheme ≅ (B K v d).restrict S.physical.ι :=
  restrictNativeFrame (B K v d) (homOfLE S.in₀)
    (originalCobleWNativePhysicalCellFrame K v p_z d (l₀ a) A₀)

set_option maxRecDepth 1600 in
def originalHorizontalLiteralNativeRight
    (a : Ax.{u}) (A₀ : D K v p_z d (l₀ a)) (A₁ : D K v p_z d (l₁ a))
    (x : W K v) (G : (OriginalCobleActualStrictTransform K).Opens)
    (S : R K v p_z d A₀ A₁ x G) :
    O S.physical.toScheme ≅ (B K v d).restrict S.physical.ι :=
  restrictNativeFrame (B K v d) (homOfLE S.in₁)
    (originalCobleWNativePhysicalCellFrame K v p_z d (l₁ a) A₁)

set_option maxRecDepth 1600 in
def originalHorizontalLiteralNativeScalar
    (a : Ax.{u}) (A₀ : D K v p_z d (l₀ a)) (A₁ : D K v p_z d (l₁ a))
    (x : W K v) (G : (OriginalCobleActualStrictTransform K).Opens)
    (S : R K v p_z d A₀ A₁ x G) :
    Γ(S.physical.toScheme,⊤) :=
  let hS : S.physical≤E K v p_z a := le_inf (S.in₀.trans A₀.inCell) (S.in₁.trans A₁.inCell)
  ((W K v).homOfLE hS).appTop
    (↑(originalCobleWNamedBidegreeModelHorizontalUnit K v p_z 1 0 a.down ^
      (6*(d : ℤ)-38*((d/6 : ℕ) : ℤ))) : Γ((E K v p_z a).toScheme,⊤))

set_option maxRecDepth 1600 in
def originalHorizontalLiteralNativeEdge
    (a : Ax.{u}) (A₀ : D K v p_z d (l₀ a)) (A₁ : D K v p_z d (l₁ a))
    (x : W K v) (G : (OriginalCobleActualStrictTransform K).Opens)
    (S : R K v p_z d A₀ A₁ x G) : Prop :=
  (originalHorizontalLiteralNativeRight K v p_z d a A₀ A₁ x G S).hom =
    (O S.physical.toScheme).globalSectionsSmul
      (originalHorizontalLiteralNativeScalar K v p_z d a A₀ A₁ x G S)≫
      (originalHorizontalLiteralNativeLeft K v p_z d a A₀ A₁ x G S).hom

set_option maxRecDepth 1600 in
def originalHorizontalLiteralNativeStatement : Prop :=
  ∀    (a : Ax.{u}) (A₀ : D K v p_z d (l₀ a)) (A₁ : D K v p_z d (l₁ a))
    (x : W K v) (G : (OriginalCobleActualStrictTransform K).Opens)
    (S : R K v p_z d A₀ A₁ x G)
    (B₀ : (Proj (grade K)).Opens) (hB : ⊤≤(e K v S.affine)⁻¹ᵁ B₀)
    (hZ : B₀≤Xo K 1) (_hX : B₀≤Xo K 0) (y : Γ(F K v,S.affine.val))
    (_hy : Ideal.Quotient.mk (I K v S.affine) y=originalCobleDVRSecondAxisNativePolyRead K v S.affine B₀ hB 1 hZ Polynomial.X)
    (_hRows : S.r₁.val-y^2*S.r₀.val∈(I K v S.affine)^2),
    originalHorizontalLiteralNativeEdge K v p_z d a A₀ A₁ x G S

end EPIPaperISexticProj.E0AlgebraicSpecialization.HorizontalLiteralTyped
