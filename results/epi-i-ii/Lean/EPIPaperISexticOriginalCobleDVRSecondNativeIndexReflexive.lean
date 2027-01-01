import EPIPaperISexticOriginalCobleDVRSecondNativeRestrictedIndex

/-! The original native Rees index on an unchanged affine does not
change when the exact inclusion is the identity. In particular the
canonical W physical atlas's whole-affine refinement uses the same
chosen corrected generator, not another representative. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U

theorem original_Coble_DVR_second_native_index_reflexive
    (U : (F K v).affineOpens) (x : F K v) (hx : x ∈ U.val) (s : actualReesIndex (I K v U)) :
    originalCobleDVRSecondNativeRestrictedIndex K v (le_rfl : U≤U) x hx s = s := by
  apply Subtype.ext
  change (F K v).presheaf.map (homOfLE (le_rfl : U.val≤U.val)).op s.val = s.val
  rw [show (homOfLE (le_rfl : U.val≤U.val) : U.val ⟶ U.val) = 𝟙 U.val from Subsingleton.elim _ _,op_id]
  exact ConcreteCategory.congr_hom ((F K v).presheaf.map_id (op U.val)) s.val

end EPIPaperISexticProj.E0AlgebraicSpecialization
