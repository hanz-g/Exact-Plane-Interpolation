import EPIPaperISexticOriginalCobleWNativePhysicalCellCoverGluing

/-! Pointwise transfer from the literal native smaller-frame data to
the already glued cell frames. Keep each actual edge coefficient
on its original physical intersection. No choice of a whole cover
or dependent global scalar composition is required here. -/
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
private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
private abbrev D (p : Cell.{u}) := OriginalCobleWNativePhysicalCellFrameData K v p_z d p
private abbrev e (p : Cell.{u}) (A : D K v p_z d p) :=
  originalCobleWNativePhysicalCellFrame K v p_z d p A
private abbrev H (p p' : Cell.{u}) := C K v p_z p⊓C K v p_z p'

def OriginalCobleWNativePhysicalEdgeReadback
    (ι : Cell.{u} → Type w) (L : ∀ p : Cell.{u}, ι p → D K v p_z d p)
    (p p' : Cell.{u}) (a : Γ((H K v p_z p p').toScheme,⊤)) : Prop :=
  ∀ (x : W K v), x∈H K v p_z p p' →
    ∃ (i : ι p) (j : ι p') (T : (W K v).Opens)
      (h₀ : T≤(L p i).physical) (h₁ : T≤(L p' j).physical),
        x∈T ∧
        (restrictNativeFrame (B K v d) (homOfLE h₁) (e K v p_z d p' (L p' j))).hom =
          (O T.toScheme).globalSectionsSmul
            (((W K v).homOfLE (le_inf (h₀.trans (L p i).inCell) (h₁.trans (L p' j).inCell))).appTop a) ≫
          (restrictNativeFrame (B K v d) (homOfLE h₀) (e K v p_z d p (L p i))).hom

set_option maxRecDepth 1600 in
theorem original_Coble_W_target_edge_pointwise_after_frame_cover
    (ι : Cell.{u} → Type w) (L : ∀ p : Cell.{u}, ι p → D K v p_z d p)
    (b : TargetFrames K v p_z d)
    (hb : ∀ (p : Cell.{u}) (i : ι p),
      restrictNativeFrame (B K v d) (homOfLE (L p i).inCell) (b p) = e K v p_z d p (L p i))
    (p p' : Cell.{u}) (a : Γ((H K v p_z p p').toScheme,⊤))
    (h : OriginalCobleWNativePhysicalEdgeReadback K v p_z d ι L p p' a)
    (x : W K v) (hx : x∈H K v p_z p p') :
    ∃ (S : (W K v).Opens) (h₀ : S≤C K v p_z p) (h₁ : S≤C K v p_z p'), x∈S ∧
      (restrictNativeFrame (B K v d) (homOfLE h₁) (b p')).hom =
      (O S.toScheme).globalSectionsSmul (((W K v).homOfLE (le_inf h₀ h₁)).appTop a) ≫
        (restrictNativeFrame (B K v d) (homOfLE h₀) (b p)).hom := by
  obtain ⟨i,j,S,u₀,u₁,hx',hs⟩ := h x hx
  let h₀ := u₀.trans (L p i).inCell
  let h₁ := u₁.trans (L p' j).inCell
  let M := B K v d
  let E₀ := restrictNativeFrame M (homOfLE u₀) (e K v p_z d p (L p i))
  let E₁ := restrictNativeFrame M (homOfLE u₁) (e K v p_z d p' (L p' j))
  have h₀' : restrictNativeFrame M (homOfLE h₀) (b p)=E₀ :=
    (actual_over_site_frame_restrict_nested M u₀ (L p i).inCell (b p)).symm.trans
      (congrArg (restrictNativeFrame M (homOfLE u₀)) (hb p i))
  have h₁' : restrictNativeFrame M (homOfLE h₁) (b p')=E₁ :=
    (actual_over_site_frame_restrict_nested M u₁ (L p' j).inCell (b p')).symm.trans
      (congrArg (restrictNativeFrame M (homOfLE u₁)) (hb p' j))
  refine ⟨S,h₀,h₁,hx',?_⟩
  exact (congrArg Iso.hom h₁').trans (hs.trans
    (congrArg (fun r => (O S.toScheme).globalSectionsSmul (((W K v).homOfLE (le_inf h₀ h₁)).appTop a)≫r)
      (congrArg Iso.hom h₀'.symm)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
