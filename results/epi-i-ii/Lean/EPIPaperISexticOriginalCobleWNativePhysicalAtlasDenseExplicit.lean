import EPIPaperISexticOriginalCobleDVRSecondGlobalWIntegral
import EPIPaperISexticOriginalCobleWNativePhysicalAtlasDenseWitnessData

/-! A single nonempty original physical overlap with the exact named
scalar determines the transition on the entire actual edge after both
target frames have been glued. Therefore the original off-A atlas is
not required to redo the ratio calculation: actual local frame
agreement and integrality suffice. Empty edges cause no issue since
the result is a pointwise physical-edge readback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules TopologicalSpace
open EPI.ActualOpenDualFrame EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u w
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev H (p p' : Cell.{u}) := C K v p_z p⊓C K v p_z p'
private abbrev E (S : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d)
    (p : Cell.{u}) (i : S.ι p) := originalCobleWNativePhysicalCellFrame K v p_z d p (S.L p i)
set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_atlas_edge_scalar_from_explicit_frame_readbacks
    (S : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d)
    (b : TargetFrames K v p_z d)
    (hb : ∀ (p : Cell.{u}) (i : S.ι p),
      restrictNativeFrame (B K v d) (homOfLE (S.L p i).inCell) (b p)=E K v p_z d S p i)
    (p p' : Cell.{u})
    (a : Γ((H K v p_z p p').toScheme,⊤))
    (T₀ : OriginalCobleWNativePhysicalEdgeWitness K v p_z d S p p' a) :
    let M := B K v d
    (restrictNativeFrame M (homOfLE (inf_le_right : H K v p_z p p'≤C K v p_z p')) (b p')).hom =
      (O (H K v p_z p p').toScheme).globalSectionsSmul a≫
      (restrictNativeFrame M (homOfLE (inf_le_left : H K v p_z p p'≤C K v p_z p)) (b p)).hom := by
  obtain ⟨i,j,T,k₀,k₁,hne,hscalar⟩ := T₀
  let _ : IsIntegral (W K v) := originalCobleDVRSecondGlobalW_isIntegral K v
  let M := B K v d
  let l₀ := (S.L p i).inCell
  let l₁ := (S.L p' j).inCell
  let h₀ := k₀.trans l₀
  let h₁ := k₁.trans l₁
  let E₀ := restrictNativeFrame M (homOfLE k₀) (E K v p_z d S p i)
  let E₁ := restrictNativeFrame M (homOfLE k₁) (E K v p_z d S p' j)
  have hL : restrictNativeFrame M (homOfLE h₀) (b p)=E₀ :=
    (actual_over_site_frame_restrict_nested M k₀ l₀ (b p)).symm.trans
      (congrArg (restrictNativeFrame M (homOfLE k₀))
        (hb p i))
  have hR : restrictNativeFrame M (homOfLE h₁) (b p')=E₁ :=
    (actual_over_site_frame_restrict_nested M k₁ l₁ (b p')).symm.trans
      (congrArg (restrictNativeFrame M (homOfLE k₁))
        (hb p' j))
  exact actual_native_two_open_edge_scalar_from_one_nonempty_witness M (C K v p_z p)
    (C K v p_z p') T h₀ h₁ hne (b p) (b p') a
      ((congrArg Iso.hom hR).trans (hscalar.trans
        (congrArg (fun e => (O T.toScheme).globalSectionsSmul
          (((W K v).homOfLE (le_inf h₀ h₁)).appTop a)≫e.hom) hL.symm)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
