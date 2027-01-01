import EPIPaperISexticOriginalCobleWChosenNativeRowFrameCover

/-! For one specified actual native row containing the W point,
keep that row when choosing the genuine cofinal first twist frame.
This strengthens the cover existence to retain the exact ancestor
required for the adjacent original Euler transitions. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory BiranII AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev R := OriginalCobleWNativeChosenRow K v
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev π := originalCobleDVRSecondGlobalProjection K v
private abbrev P (U : (F K v).affineOpens) (r : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U r).val
theorem original_Coble_W_chosen_native_row_framed_refinement_at_point
    (p : Cell.{u}) (T : R K v) (x : W K v) (hx : x∈C K v p_z p)
    (hT : f K v x∈P K v T.affine T.index) :
    ∃ S : OriginalCobleWNativeChosenRowFramedRefinement K v T d,
      x∈(originalCobleWNativeChosenRowFramedCellData K v p_z d p T S).physical := by
  let y := π K v (f K v x)
  obtain ⟨U,hU,hy,hD,⟨e⟩,hr⟩ := original_Coble_DVR_second_principal_refine_to_first_native_twist_frame K v
    T.affine T.index (f K v x) hT d (2*(d/6))
  let S : OriginalCobleWNativeChosenRowFramedRefinement K v T d := ⟨U,hU,y,hy,hD,e⟩
  exact ⟨S,⟨hx,hr⟩⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
