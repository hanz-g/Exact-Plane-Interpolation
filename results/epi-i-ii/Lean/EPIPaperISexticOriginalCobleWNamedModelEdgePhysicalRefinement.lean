import EPIPaperISexticOriginalCobleWNamedBidegreeModelOverlap
import EPIActualNativeFrameCommonRefinement

/-! Exact original model transition scalars on any true smaller
physical overlap, obtained from the actual whole edge and the same
over-site frame restriction. Supplies both ordered directions and diagonal. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev C (i j : Fin 2) := originalCobleDVRSecondWActualEulerCell K v p_z i j
private abbrev M (h : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K v p_z h q
private abbrev E (h : ℤ) (q : ℕ) (i j : Fin 2) := originalCobleWNamedBidegreeCellFrame K v p_z h q i j

set_option maxRecDepth 1600 in
theorem original_Coble_W_named_model_horizontal_edge_on_any_physical_refinement
    (h : ℤ) (q : ℕ) (i k j : Fin 2) (T : (W K v).Opens)
    (h₀ : T≤C K v p_z i j) (h₁ : T≤C K v p_z k j) :
    let H := C K v p_z i j⊓C K v p_z k j
    let l : T≤H := le_inf h₀ h₁
    let a := ((W K v).homOfLE l).appTop (↑(originalCobleWNamedBidegreeModelHorizontalUnit K v p_z i k j^h) : Γ(H.toScheme,⊤))
    (restrictNativeFrame (M K v p_z h q) (homOfLE h₁) (E K v p_z h q k j)).hom =
    (O T.toScheme).globalSectionsSmul a≫(restrictNativeFrame (M K v p_z h q) (homOfLE h₀) (E K v p_z h q i j)).hom := by
  let H := C K v p_z i j⊓C K v p_z k j
  let l : T≤H := le_inf h₀ h₁
  let z : Γ(H.toScheme,⊤) := ↑(originalCobleWNamedBidegreeModelHorizontalUnit K v p_z i k j^h)
  let N := M K v p_z h q
  let e₀ := E K v p_z h q i j
  let e₁ := E K v p_z h q k j
  let F₀ := restrictNativeFrame N (homOfLE (inf_le_left : H≤C K v p_z i j)) e₀
  let F₁ := restrictNativeFrame N (homOfLE (inf_le_right : H≤C K v p_z k j)) e₁
  have hRaw := original_Coble_W_named_model_horizontal_edge K v p_z h q i k j
  have hE₀ := over_site_and_direct_native_subopen_frame_eq (inf_le_left : H≤C K v p_z i j) N e₀
  have hE₁ := over_site_and_direct_native_subopen_frame_eq (inf_le_right : H≤C K v p_z k j) N e₁
  have hF : F₁.hom=(O H.toScheme).globalSectionsSmul z≫F₀.hom :=
    (congrArg Iso.hom hE₁).trans (hRaw.trans
      (congrArg (fun r => (O H.toScheme).globalSectionsSmul z≫r) (congrArg Iso.hom hE₀.symm)))
  have hs := actual_over_site_frame_scalar_restrict N l F₀ F₁ z hF
  have hr₀ := actual_over_site_frame_restrict_nested N l (inf_le_left : H≤C K v p_z i j) e₀
  have hr₁ := actual_over_site_frame_restrict_nested N l (inf_le_right : H≤C K v p_z k j) e₁
  exact (congrArg Iso.hom hr₁.symm).trans (hs.trans
    (congrArg (fun r => (O T.toScheme).globalSectionsSmul (((W K v).homOfLE l).appTop z)≫r)
      (congrArg Iso.hom hr₀)))

set_option maxRecDepth 1600 in
theorem original_Coble_W_named_model_vertical_edge_on_any_physical_refinement
    (h : ℤ) (q : ℕ) (i j k : Fin 2) (T : (W K v).Opens)
    (h₀ : T≤C K v p_z i j) (h₁ : T≤C K v p_z i k) :
    let H := C K v p_z i j⊓C K v p_z i k
    let l : T≤H := le_inf h₀ h₁
    let a := ((W K v).homOfLE l).appTop (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z i j k^q) : Γ(H.toScheme,⊤))
    (restrictNativeFrame (M K v p_z h q) (homOfLE h₁) (E K v p_z h q i k)).hom =
    (O T.toScheme).globalSectionsSmul a≫(restrictNativeFrame (M K v p_z h q) (homOfLE h₀) (E K v p_z h q i j)).hom := by
  let H := C K v p_z i j⊓C K v p_z i k
  let l : T≤H := le_inf h₀ h₁
  let z : Γ(H.toScheme,⊤) := ↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z i j k^q)
  let N := M K v p_z h q
  let e₀ := E K v p_z h q i j
  let e₁ := E K v p_z h q i k
  let F₀ := restrictNativeFrame N (homOfLE (inf_le_left : H≤C K v p_z i j)) e₀
  let F₁ := restrictNativeFrame N (homOfLE (inf_le_right : H≤C K v p_z i k)) e₁
  have hRaw := original_Coble_W_named_model_vertical_edge K v p_z h q i j k
  have hE₀ := over_site_and_direct_native_subopen_frame_eq (inf_le_left : H≤C K v p_z i j) N e₀
  have hE₁ := over_site_and_direct_native_subopen_frame_eq (inf_le_right : H≤C K v p_z i k) N e₁
  have hF : F₁.hom=(O H.toScheme).globalSectionsSmul z≫F₀.hom :=
    (congrArg Iso.hom hE₁).trans (hRaw.trans
      (congrArg (fun r => (O H.toScheme).globalSectionsSmul z≫r) (congrArg Iso.hom hE₀.symm)))
  have hs := actual_over_site_frame_scalar_restrict N l F₀ F₁ z hF
  have hr₀ := actual_over_site_frame_restrict_nested N l (inf_le_left : H≤C K v p_z i j) e₀
  have hr₁ := actual_over_site_frame_restrict_nested N l (inf_le_right : H≤C K v p_z i k) e₁
  exact (congrArg Iso.hom hr₁.symm).trans (hs.trans
    (congrArg (fun r => (O T.toScheme).globalSectionsSmul (((W K v).homOfLE l).appTop z)≫r)
      (congrArg Iso.hom hr₀)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
