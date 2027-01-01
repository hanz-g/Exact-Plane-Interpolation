import EPIPaperISexticOriginalCobleWNativeHorizontalRefinedCoeffWitnessData
import EPIPaperISexticOriginalCobleWNativeHorizontalScalarEval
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
theorem original_Coble_W_native_horizontal_edge_from_refined_coeff_witness
    (ι : Cell.{u} → Type w) (L : ∀ p : Cell.{u}, ι p → D K v p_z d p) (a : Ax.{u})
    (h : OriginalCobleWNativeHorizontalRefinedCoeffWitness K v p_z d ι L a) :
    OriginalCobleWNativePhysicalEdgeReadback K v p_z d ι L (l₀ a) (l₁ a)
      (↑(originalCobleWNamedBidegreeModelHorizontalUnit K v p_z 1 0 a.down ^
        (6*(d : ℤ)-38*((d/6 : ℕ) : ℤ))) : Γ((E K v p_z a).toScheme,⊤)) := by
  intro x hx
  obtain ⟨i₀,i₁,T,B₀,hB,hZ,hX,y,hy,hRows⟩ := h x hx
  refine ⟨i₀,i₁,T.physical,T.in₀,T.in₁,T.mem,?_⟩
  exact originalCobleWNativeHorizontalScalarEval K v p_z d
    a (L (l₀ a) i₀) (L (l₁ a) i₁) x ⊤ T B₀ hB hZ hX y hy hRows

end EPIPaperISexticProj.E0AlgebraicSpecialization
