import EPIPaperISexticOriginalCobleWNativePhysicalAtlas
import EPIPaperISexticOriginalCobleWNativePhysicalCellEdgePointwise
import EPIActualNativeFrameScalarDenseDetection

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
theorem original_Coble_W_actual_atlas_pointwise_from_explicit_global_scalar
    (S : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d)
    (b : TargetFrames K v p_z d)
    (hb : ∀ (p : Cell.{u}) (i : S.ι p),
      restrictNativeFrame (B K v d) (homOfLE (S.L p i).inCell) (b p)=E K v p_z d S p i)
    (p p' : Cell.{u})
    (a : Γ((H K v p_z p p').toScheme,⊤))
    (hAll : (restrictNativeFrame (B K v d) (homOfLE (inf_le_right : H K v p_z p p'≤C K v p_z p')) (b p')).hom =
      (O (H K v p_z p p').toScheme).globalSectionsSmul a≫
      (restrictNativeFrame (B K v d) (homOfLE (inf_le_left : H K v p_z p p'≤C K v p_z p)) (b p)).hom) :
    OriginalCobleWNativePhysicalEdgeReadback K v p_z d S.ι S.L p p' a := by
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (S.covers p hx.1)
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (S.covers p' hx.2)
  let T := (S.L p i).physical⊓(S.L p' j).physical
  let M := B K v d
  let l₀ := (S.L p i).inCell
  let l₁ := (S.L p' j).inCell
  let h₀ : T≤(S.L p i).physical := inf_le_left
  let h₁ : T≤(S.L p' j).physical := inf_le_right
  let l : T≤H K v p_z p p' := le_inf (h₀.trans l₀) (h₁.trans l₁)
  have hL := congrArg (restrictNativeFrame M (homOfLE h₀))
    (hb p i)
  have hR := congrArg (restrictNativeFrame M (homOfLE h₁))
    (hb p' j)
  have hLocal := actual_over_site_frame_scalar_on_common_refinement M
    (inf_le_left : H K v p_z p p'≤C K v p_z p) (inf_le_right : H K v p_z p p'≤C K v p_z p')
    l₀ l₁ h₀ h₁ l (b p) (b p') a hAll
  exact ⟨i,j,T,h₀,h₁,⟨hi,hj⟩,
    (congrArg Iso.hom hR.symm).trans (hLocal.trans
      (congrArg (fun e => (O T.toScheme).globalSectionsSmul (((W K v).homOfLE l).appTop a)≫e.hom) hL))⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
