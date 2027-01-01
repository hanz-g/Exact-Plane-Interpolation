import EPIPaperISexticOriginalCobleWActualHorizontalNativeFramePointRefinement
import EPIPaperISexticOriginalCobleWNativePhysicalCellEdgePointwise
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory BiranII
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

/-- Pointwise actual native coefficient geometry before scalar
comparison. This stores original labelled physical rows and the exact
refined ring coordinate plus the same conormal square relation. -/
def OriginalCobleWNativeHorizontalRefinedCoeffWitness
    (ι : Cell.{u} → Type w) (L : ∀ p : Cell.{u}, ι p → D K v p_z d p)
    (a : Ax.{u}) : Prop :=
  ∀ x : W K v, x∈E K v p_z a →
    ∃ (i₀ : ι (l₀ a)) (i₁ : ι (l₁ a))
      (T : R K v p_z d (L (l₀ a) i₀) (L (l₁ a) i₁) x ⊤)
      (B₀ : (Proj (grade K)).Opens) (hB : ⊤≤(e K v T.affine)⁻¹ᵁ B₀)
      (hZ : B₀≤Xo K 1) (_hX : B₀≤Xo K 0) (y : Γ(F K v,T.affine.val)),
      Ideal.Quotient.mk (I K v T.affine) y =
        originalCobleDVRSecondAxisNativePolyRead K v T.affine B₀ hB 1 hZ Polynomial.X ∧
      T.r₁.val-y^2*T.r₀.val∈(I K v T.affine)^2


end EPIPaperISexticProj.E0AlgebraicSpecialization
