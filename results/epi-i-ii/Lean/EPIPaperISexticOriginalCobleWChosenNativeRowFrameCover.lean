import EPIPaperISexticOriginalCobleWNativePhysicalCellFrameFromFirst
import EPIPaperISexticOriginalCobleDVRSecondPrincipalFirstTwistRefinement

/-! Retain the original chosen native row in the index of the actual
physical frame cover. This lets every later physical frame comparison
reuse the correct original Euler row and its exact smaller-affine
restriction. No arbitrary unlabelled chart is substituted. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPIPaperISexticProj OriginalWNativeHomGeometry
open EPIPaperI.CobleSecondBlowupChart BiranII EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u w
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev π := originalCobleDVRSecondGlobalProjection K v
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev P (U : (F K v).affineOpens) (r : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U r).val
private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
private abbrev L (d : ℕ) := originalCobleDVRFirstMarkedPlaneTwist K v d (2*(d/6))
structure OriginalCobleWNativeChosenRow where
  affine : (F K v).affineOpens
  index : actualReesIndex (I K v affine)

structure OriginalCobleWNativeChosenRowFramedRefinement
    (A : OriginalCobleWNativeChosenRow K v) (d : ℕ) where
  affine : (F K v).affineOpens
  smaller : affine ≤ A.affine
  point : F K v
  mem : point∈affine.val
  domain : IsDomain Γ(F K v,affine.val)
  frame : O affine.val.toScheme ≅ (L K v d).restrict affine.val.ι

abbrev originalCobleWNativeChosenRowFramedIndex
    {A : OriginalCobleWNativeChosenRow K v} {d : ℕ}
    (B : OriginalCobleWNativeChosenRowFramedRefinement K v A d) :=
  originalCobleDVRSecondNativeRestrictedIndex K v B.smaller B.point B.mem A.index

variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)

def originalCobleWNativeChosenRowFramedCellData
    (p : Cell.{u}) (A : OriginalCobleWNativeChosenRow K v)
    (B : OriginalCobleWNativeChosenRowFramedRefinement K v A d) :
    OriginalCobleWNativePhysicalCellFrameData K v p_z d p :=
  originalCobleWNativePhysicalCellFrameData_of_first_twist K v p_z d p B.affine
    (originalCobleWNativeChosenRowFramedIndex K v B) B.domain B.frame

theorem original_Coble_W_chosen_native_rows_give_framed_physical_cell_cover
    (p : Cell.{u}) {ι : Type w} (row : ι → OriginalCobleWNativeChosenRow K v)
    (hCov : ∀ x : W K v, x∈C K v p_z p → ∃ i : ι,
      f K v x ∈ P K v (row i).affine (row i).index) :
    C K v p_z p ≤
      ⨆ z : Σ i : ι, OriginalCobleWNativeChosenRowFramedRefinement K v (row i) d,
        (originalCobleWNativeChosenRowFramedCellData K v p_z d p (row z.1) z.2).physical := by
  intro x hx
  obtain ⟨i,hi⟩ := hCov x hx
  let R := row i
  let y := π K v (f K v x)
  obtain ⟨V,hV,hy,hD,⟨e⟩,hr⟩ :=
    original_Coble_DVR_second_principal_refine_to_first_native_twist_frame K v
      R.affine R.index (f K v x) hi d (2*(d/6))
  let B : OriginalCobleWNativeChosenRowFramedRefinement K v R d :=
    ⟨V,hV,y,hy,hD,e⟩
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i,B⟩,⟨hx,hr⟩⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
