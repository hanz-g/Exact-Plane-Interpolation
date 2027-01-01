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
theorem original_Coble_W_native_actual_edge_diagonal_from_explicit_model
    (A : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d) (p : Cell.{u})
    (a : Γ((H K v p_z p p).toScheme,⊤))
    (M : (W K v).Modules)
    (m : O (C K v p_z p).toScheme ≅ M.restrict (C K v p_z p).ι)
    (hm : ∀ (T : (W K v).Opens) (l : T≤C K v p_z p),
      (restrictNativeFrame M (homOfLE l) m).hom =
        (O T.toScheme).globalSectionsSmul (((W K v).homOfLE (le_inf l l)).appTop a)≫
        (restrictNativeFrame M (homOfLE l) m).hom) :
    OriginalCobleWNativePhysicalEdgeReadback K v p_z d A.ι A.L p p a := by
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (A.covers p hx.1)
  let T := (A.L p i).physical
  let l : T≤C K v p_z p := (A.L p i).inCell
  let e : O T.toScheme ≅ (B K v d).restrict T.ι :=
    restrictNativeFrame (B K v d) (homOfLE (le_rfl (a := T))) (b K v p_z d A p i)
  let m' : O T.toScheme ≅ M.restrict T.ι := restrictNativeFrame M (homOfLE l) m
  let s : Γ(T.toScheme,⊤) := ((W K v).homOfLE (le_inf l l)).appTop a
  have hM : m'.hom=(O T.toScheme).globalSectionsSmul s≫m'.hom := hm T l
  exact ⟨i,i,T,le_rfl,le_rfl,hi,actual_native_diagonal_frame_scalar_from_model e m' s hM⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
