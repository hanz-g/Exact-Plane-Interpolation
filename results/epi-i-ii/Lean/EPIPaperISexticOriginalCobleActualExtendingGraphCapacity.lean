import EPIPaperISexticOriginalCobleActualExtendingResiduePolynomialLinear
import EPIPaperISexticOriginalCobleActualExtendingWeightedReadbackRange
import EPIPaperISexticOriginalCobleActualWHomFiniteAllDegrees
import EPIActualQuotientRepresentativeFinrank
import EPIPaperISexticOriginalCobleOppositeGraphCapacityRank
import EPIPaperISexticOriginalCobleWActualNamedHomSheafThroughObjects

/-! The genuine original extending Hom generic rank obeys the opposite weighted graph-row
capacity, using the exact native residue polynomial injection. This is the intermediate step of
Paper I §13.3–13.4 before imposing the two-contact equations. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame
open EPIPaperI.CobleWBranchSeries EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox EPI.ProductTwistLaurentBounds
open scoped AlgebraicGeometry Polynomial BigOperators
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev cell : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev P₀ (d t : ℕ) : OriginalCobleActualWPolynomialFrameChart K (v K) d t :=
  originalCobleWCanonicalActualFramedPolynomialCell K d t cell
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev H (d t : ℕ) := A K t ⟶ B K d
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))
private abbrev HW (d t : ℕ) := (AW K).obj (A K t) ⟶ (AW K).obj (B K d)
private abbrev j := (originalCobleDVRSecondGenericOpen K (v K)).ι
private abbrev G (d t : ℕ) := (A K t).restrict (j K) ⟶ (B K d).restrict (j K)

set_option maxRecDepth 4096 in
theorem original_coble_actual_generic_rank_le_opposite_graph_capacity
    (d t h p : ℕ) (u₀ : ℤ)
    (hh : (h : ℤ)=6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ))
    (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=d/6+20*h) :
    letI := originalCobleExtendingGenericFractionModule K (v K) d (d/6) t
    FiniteDimensional (FractionRing (PowerSeries K)) (G K d t) ∧
      Module.finrank (FractionRing (PowerSeries K)) (G K d t) ≤
        ∑ j : Fin (p+1), (h+2*(p-j.val)+1-20*((u₀-2*(j.val : ℤ)).toNat)) := by
  let _ := originalCobleExtensionHomModule K (v K) d t
  let _ := originalCobleExtensionWHomModule K (v K) d t
  let _ := originalCobleExtendingGenericFractionModule K (v K) d (d/6) t
  obtain ⟨eW⟩ := original_Coble_W_actual_named_Hom_sheaf_through_objects K d t
  let E : nativeLinearHomModuleSheaf ((AW K).obj (A K t)) ((AW K).obj (B K d)) ≅
      originalCobleWNamedBidegreeLine K (v K) (z K) h (d/6) :=
    eW ≪≫ eqToIso (congrArg
    (fun n : ℤ => originalCobleWNamedBidegreeLine K (v K) (z K) n (d/6)) hh.symm)
  have hW : FiniteDimensional K (HW K d t) := original_Coble_actual_whole_W_Hom_finite K d t
  obtain ⟨hGF,hEq,_⟩ := originalCoble_extending_Hom_generic_finrank_le_actual_W K (v K) d t hW
  let _ := weightedPolynomialSubspace_finite K (originalCobleEulerAllBranchParameter K) h (d/6) t
  let S := OriginalCobleOldWeightedPolynomialSpace K h (d/6) t
  let T := originalCobleExtensionHomTauLinear K (v K) d t
  let q := originalCobleActualExtendingResiduePolynomialLinear K d t
  let R (m : H K d t) := originalCobleActualWPolynomialReadback K (v K) d t (P₀ K d t) ((AW K).map m)
  have hMember := original_Coble_actual_extending_weighted_readback_range K d t h E
  have hRank := EPI.ActualQuotientPredicateTransfer.quotient_finrank_le_submodule_of_representatives
    T.range q R (original_Coble_actual_extending_residue_polynomial_injective K d t)
    (original_Coble_actual_extending_residue_polynomial_on_representative K d t) S
    hMember
  exact ⟨hGF,hEq.le.trans (hRank.trans
    (original_Coble_old_constraint_finrank_le_opposite_graph_row_capacity K h (d/6) p t u₀ ht hN))⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
