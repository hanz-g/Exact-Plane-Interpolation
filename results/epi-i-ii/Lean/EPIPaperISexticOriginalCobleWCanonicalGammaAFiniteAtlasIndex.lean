import EPIPaperISexticOriginalCobleWCanonicalActualTargetFrames
import EPIPaperISexticOriginalCobleWActualGammaAPrescribedNativeRows
import EPIPaperISexticOriginalCobleDVRActualGammaAFirstPhysicalProductFrame
import EPIPaperISexticOriginalCobleDVRSecondNativeIndexReflexive

/-! A single actual finite physical chart entry of the ORIGINAL
canonical W atlas. It is the same chosen A,Q.s, actual radius u
and plane X₀ first product frame, with no smaller affine imposed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenDualFrame BiranII
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev P := originalCobleDVRActualEulerChosenReciprocalOrdered K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A K)
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev I := (originalCobleDVRSecondCenter K (v K)).ideal (U K)
private abbrev S (d : ℕ) := originalCobleWCanonicalActualEulerPhysicalAtlas K d
private abbrev p₀ : Cell.{u} := (⟨1⟩,⟨0⟩)

def originalCobleWCanonicalGammaAFiniteRow : OriginalCobleWActualGammaARow K (A K) (Q K) 0 :=
  Classical.choose (original_Coble_W_actual_GammaA_prescribed_finite_rows K (A K) (Q K))

theorem original_Coble_W_canonical_finite_row_index :
    (originalCobleWCanonicalGammaAFiniteRow K).index = (Q K).s := by
  have h := Classical.choose_spec (original_Coble_W_actual_GammaA_prescribed_finite_rows K (A K) (Q K))
  exact (Classical.choose_spec h).1

def originalCobleWCanonicalGammaAFiniteRowChoice :
    OriginalCobleWActualEulerNativeRowChoice K (A K) (Q K) (P K) 1 0 :=
  .gammaA rfl (originalCobleWCanonicalGammaAFiniteRow K)

def originalCobleWCanonicalGammaAFiniteRefinement (d : ℕ)
    (x : F K) (hx : x ∈ (U K).val) :
    OriginalCobleWNativeChosenRowFramedRefinement K (v K)
      (originalCobleWActualEulerNativeChosenRow K (originalCobleWCanonicalGammaAFiniteRowChoice K)) d :=
  { affine := U K
    smaller := le_rfl
    point := x
    mem := hx
    domain := originalCobleDVRFirst_nonempty_affine_sections_domain K (v K) (U K) x hx
    frame := originalCobleActualGammaAFirstPhysicalProductFrame K (A K) d (2*(d/6)) }

def originalCobleWCanonicalGammaAFiniteAtlasIndex (d : ℕ) (x : F K) (hx : x ∈ (U K).val) :
    (S K d).ι p₀ :=
  ⟨originalCobleWCanonicalGammaAFiniteRowChoice K,originalCobleWCanonicalGammaAFiniteRefinement K d x hx⟩

theorem original_Coble_W_canonical_GammaA_finite_refinement_index (d : ℕ) (x : F K) (hx : x ∈ (U K).val) :
    (show actualReesIndex (I K) from originalCobleWNativeChosenRowFramedIndex K (v K)
      (originalCobleWCanonicalGammaAFiniteRefinement K d x hx)) = (Q K).s :=
  (original_Coble_DVR_second_native_index_reflexive K (v K) (U K) x hx
    (originalCobleWCanonicalGammaAFiniteRow K).index).trans (original_Coble_W_canonical_finite_row_index K)

theorem original_Coble_W_canonical_GammaA_finite_data_eq (d : ℕ) (x : F K) (hx : x ∈ (U K).val) :
    (S K d).L p₀ (originalCobleWCanonicalGammaAFiniteAtlasIndex K d x hx) =
      originalCobleWNativePhysicalCellFrameData_of_first_twist K (v K) (z K) d p₀ (U K) (Q K).s
        (originalCobleDVRFirst_nonempty_affine_sections_domain K (v K) (U K) x hx)
        (originalCobleActualGammaAFirstPhysicalProductFrame K (A K) d (2*(d/6))) := by
  let E := originalCobleWNativePhysicalCellFrameData_of_first_twist K (v K) (z K) d p₀ (U K)
  let hD := originalCobleDVRFirst_nonempty_affine_sections_domain K (v K) (U K) x hx
  let a := originalCobleActualGammaAFirstPhysicalProductFrame K (A K) d (2*(d/6))
  change E (originalCobleWNativeChosenRowFramedIndex K (v K)
      (originalCobleWCanonicalGammaAFiniteRefinement K d x hx)) hD a = E (Q K).s hD a
  exact congrArg (fun t : actualReesIndex (I K) => E t hD a)
    (original_Coble_W_canonical_GammaA_finite_refinement_index K d x hx)

end EPIPaperISexticProj.E0AlgebraicSpecialization
