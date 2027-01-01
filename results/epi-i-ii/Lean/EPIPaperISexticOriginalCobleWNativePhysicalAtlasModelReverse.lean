import EPIPaperISexticOriginalCobleWNativePhysicalAtlas
import EPIPaperISexticOriginalCobleWNativePhysicalCellEdgePointwise
import EPIActualNativeReverseFrameFromModel

/-! Generic actual physical-atlas reversal for explicit model frames
whose own exact local scalar readbacks are supplied. This lemma has
no named-model, degree, or horizontal/vertical direction reduction. -/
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
private abbrev b (A : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d)
    (p : Cell.{u}) (i : A.ι p) :=
  originalCobleWNativePhysicalCellFrame K v p_z d p (A.L p i)

set_option maxRecDepth 1600 in
theorem original_Coble_W_native_actual_edge_reverse_from_explicit_model
    (A : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d) (p p' : Cell.{u})
    (a : Γ((H K v p_z p p').toScheme,⊤)) (a' : Γ((H K v p_z p' p).toScheme,⊤))
    (M : (W K v).Modules)
    (m₀ : O (C K v p_z p).toScheme ≅ M.restrict (C K v p_z p).ι)
    (m₁ : O (C K v p_z p').toScheme ≅ M.restrict (C K v p_z p').ι)
    (h : OriginalCobleWNativePhysicalEdgeReadback K v p_z d A.ι A.L p p' a)
    (hf : ∀ (T : (W K v).Opens) (l₀ : T≤C K v p_z p) (l₁ : T≤C K v p_z p'),
      (restrictNativeFrame M (homOfLE l₁) m₁).hom =
        (O T.toScheme).globalSectionsSmul (((W K v).homOfLE (le_inf l₀ l₁)).appTop a)≫
        (restrictNativeFrame M (homOfLE l₀) m₀).hom)
    (hr : ∀ (T : (W K v).Opens) (l₀ : T≤C K v p_z p) (l₁ : T≤C K v p_z p'),
      (restrictNativeFrame M (homOfLE l₀) m₀).hom =
        (O T.toScheme).globalSectionsSmul (((W K v).homOfLE (le_inf l₁ l₀)).appTop a')≫
        (restrictNativeFrame M (homOfLE l₁) m₁).hom) :
    OriginalCobleWNativePhysicalEdgeReadback K v p_z d A.ι A.L p' p a'  := by
  intro x hx
  obtain ⟨i,j,T,h₀,h₁,hmem,hT⟩ := h x ⟨hx.2,hx.1⟩
  let l₀ : T≤C K v p_z p := h₀.trans (A.L p i).inCell
  let l₁ : T≤C K v p_z p' := h₁.trans (A.L p' j).inCell
  let e₀ : O T.toScheme ≅ (B K v d).restrict T.ι :=
    restrictNativeFrame (B K v d) (homOfLE h₀) (b K v p_z d A p i)
  let e₁ : O T.toScheme ≅ (B K v d).restrict T.ι :=
    restrictNativeFrame (B K v d) (homOfLE h₁) (b K v p_z d A p' j)
  let m₀' : O T.toScheme ≅ M.restrict T.ι := restrictNativeFrame M (homOfLE l₀) m₀
  let m₁' : O T.toScheme ≅ M.restrict T.ι := restrictNativeFrame M (homOfLE l₁) m₁
  let s : Γ(T.toScheme,⊤) := ((W K v).homOfLE (le_inf l₀ l₁)).appTop a
  let s' : Γ(T.toScheme,⊤) := ((W K v).homOfLE (le_inf l₁ l₀)).appTop a'
  have hF : m₁'.hom=(O T.toScheme).globalSectionsSmul s≫m₀'.hom := hf T l₀ l₁
  have hR : m₀'.hom=(O T.toScheme).globalSectionsSmul s'≫m₁'.hom := hr T l₀ l₁
  exact ⟨j,i,T,h₁,h₀,hmem,actual_native_reverse_frame_scalar_from_model e₀ e₁ m₀' m₁' s s' hT hF hR⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
