import EPIPaperISexticOriginalCobleOldLeftDenseRestriction
import TauCeti.AlgebraicGeometry.Modules.Sections

/-! Restriction to the actual puncture is injective on the actual
glued positive twist over every open. This uses the proof on the
left Rees arm and the actual two-open covering of the glued scheme. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleOld_left_sup_puncture :
    originalCobleOldLeftImage K ⊔ originalCobleOldDensePuncture K = ⊤ := by
  let π := originalCobleGluedOldProjection K
  have hBase : originalOpen K ⊔ originalCobleMarkedPlaneComplement K = ⊤ := by
    have h := originalTwoBaseArms_cover (originalCobleOldRosterA K) (originalCobleOldRosterB K)
      (originalCobleOldCenterIdeal K) rfl
    rw [originalX₀CoverParameterization_range (K := K), Scheme.Opens.opensRange_ι,
      originalCobleOldCenter_complement_eq K] at h
    exact h
  change (π ⁻¹ᵁ originalOpen K) ⊔ (π ⁻¹ᵁ originalCobleMarkedPlaneComplement K) = ⊤
  rw [← π.preimage_sup, hBase, π.preimage_top]

private theorem module_map_comp_of_le {Y : Scheme.{u}} (M : Y.Modules)
    {A B C : Y.Opens} (i : A ≤ B) (j : B ≤ C) (k : A ≤ C) (x : Γ(M,C)) :
    M.presheaf.map (homOfLE i).op (M.presheaf.map (homOfLE j).op x) =
      M.presheaf.map (homOfLE k).op x := by
  have he : (homOfLE i : A ⟶ B) ≫ (homOfLE j : B ⟶ C) = homOfLE k := Subsingleton.elim _ _
  have hcomp :
      M.presheaf.map ((homOfLE i : A ⟶ B) ≫ (homOfLE j : B ⟶ C)).op x =
        M.presheaf.map (homOfLE i).op (M.presheaf.map (homOfLE j).op x) := by
    rw [op_comp, Functor.map_comp_apply]
  exact hcomp.symm.trans (congrArg (fun e : A ⟶ C => M.presheaf.map e.op x) he)

theorem originalCobleOldPulledTwist_restrict_puncture_injective (d : ℕ)
    (V : (OriginalCobleGluedOldArm K).Opens) :
    Function.Injective ((originalCobleOldPulledPlaneTwist K (d : ℤ)).presheaf.map
      (homOfLE (inf_le_left : V ⊓ originalCobleOldDensePuncture K ≤ V)).op) := by
  let Y := OriginalCobleGluedOldArm K
  let M := originalCobleOldPulledPlaneTwist K (d : ℤ)
  let L := originalCobleOldLeftImage K
  let P := originalCobleOldDensePuncture K
  let C : Bool → Y.Opens
    | false => L
    | true => P
  have hC : (⨆ b, C b) = ⊤ := by
    have hL : L ≤ ⨆ b, C b := le_iSup C false
    have hP : P ≤ ⨆ b, C b := le_iSup C true
    exact le_antisymm le_top ((originalCobleOld_left_sup_puncture K).ge.trans (sup_le hL hP))
  intro s t h
  have hR (A : Y.Opens) (hA : A ≤ V) (hAP : A ≤ P) :
      M.presheaf.map (homOfLE hA).op s = M.presheaf.map (homOfLE hA).op t := by
    let eA : A ≤ V ⊓ P := le_inf hA hAP
    exact (module_map_comp_of_le M eA inf_le_left hA s).symm.trans
      ((congrArg (M.presheaf.map (homOfLE eA).op).hom h).trans
        (module_map_comp_of_le M eA inf_le_left hA t))
  apply sections_ext_of_iSup_eq_top hC
  intro A _ b hAB hAV
  cases b
  · have hAL : A ≤ L := hAB
    let B := A ⊓ P
    have hB : B ≤ V := inf_le_left.trans hAV
    have hBP : B ≤ P := inf_le_right
    apply originalCobleOldPulledTwist_left_restrict_puncture_injective K d A hAL
    exact (module_map_comp_of_le M inf_le_left hAV hB s).trans
      ((hR B hB hBP).trans (module_map_comp_of_le M inf_le_left hAV hB t).symm)
  · exact hR A hAV hAB

end EPIPaperISexticProj.E0AlgebraicSpecialization
