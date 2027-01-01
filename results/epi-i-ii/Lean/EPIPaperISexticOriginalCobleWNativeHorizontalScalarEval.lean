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

set_option maxRecDepth 1600 in
theorem originalCobleWNativeHorizontalScalarEval
    (a : Ax.{u}) (A₀ : D K v p_z d (l₀ a)) (A₁ : D K v p_z d (l₁ a))
    (x : W K v) (G : (OriginalCobleActualStrictTransform K).Opens) (T : R K v p_z d A₀ A₁ x G)
    (B₀ : (Proj (grade K)).Opens) (hB : ⊤≤(e K v T.affine)⁻¹ᵁ B₀)
    (hZ : B₀≤Xo K 1) (hX : B₀≤Xo K 0) (y : Γ(F K v,T.affine.val))
    (hy : Ideal.Quotient.mk (I K v T.affine) y=originalCobleDVRSecondAxisNativePolyRead K v T.affine B₀ hB 1 hZ Polynomial.X)
    (hRows : T.r₁.val-y^2*T.r₀.val∈(I K v T.affine)^2) : type_of% (
  @original_Coble_W_horizontal_actual_physical_frame_point_refinement K _ _ _ v p_z d
    a A₀ A₁ x G T B₀ hB hZ hX y hy hRows
  ) :=
  @original_Coble_W_horizontal_actual_physical_frame_point_refinement K _ _ _ v p_z d
    a A₀ A₁ x G T B₀ hB hZ hX y hy hRows

end EPIPaperISexticProj.E0AlgebraicSpecialization
