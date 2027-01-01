import EPILiftSectionCriterion

/-! Splitting of the conormal row on the original curve is equivalent
to lifting the prescribed global section. The splitting, if it exists,
is unique, though lifts of the section need not be unique. -/
namespace EPI.ActualNormalConnecting.Realized
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow EPI.ExtRow.Thickening LineExtension
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  [Y.Over (Spec (CommRingCat.of k))] (i : Y ⟶ X) {ε : Γ(X, ⊤)}
  (T : Thickening ε (central i)) (M : InvertibleSheaf X)
  (C : Realized k ((pullback i).obj M.obj))

def Lifts : Prop := ∃ v : Γ(M.obj,⊤), i.pullbackSections M.obj ⊤ v = C.section₀

def obstructionOnTotal : Cohomology (M.obj ⊗ central i) 1 :=
  cohomologyδ (T.overLine M).short 0 1 rfl (element (T.p ≫ imageArrow i M C))

theorem reduction_iff (hp : T.p = quotient i) (v : Γ(M.obj,⊤)) :
    (M.obj.unitHomEquivTop.symm v : unitLine X ⟶ M.obj) ≫ (T.overLine M).p =
        T.p ≫ imageArrow i M C ↔
      i.pullbackSections M.obj ⊤ v = C.section₀ := by
  let f : line X ⟶ M.obj := M.obj.unitHomEquivTop.symm v
  have a : imageArrow i M C ≫ (projection i M).hom =
      (pushforward i).map (sectionArrow i M C) :=
    (Category.assoc _ _ _).trans (by rw [Iso.inv_hom_id,Category.comp_id])
  refine (cancel_mono (projection i M).hom).symm.trans ?_
  have l : (f ≫ (T.overLine M).p) ≫ (projection i M).hom = f ≫ nativePushPullLineUnit i M.obj :=
    (Category.assoc _ _ _).trans (congrArg (fun t : M.obj ⟶ _ => f ≫ t) (line_reduction i M T hp))
  have r : (T.p ≫ imageArrow i M C) ≫ (projection i M).hom =
      quotient i ≫ (pushforward i).map (sectionArrow i M C) := by
    rw [Category.assoc,a,hp]
  exact (congrArg₂ Eq l r).to_iff.trans (lift_to_fibre i M.obj v C.section₀)

theorem obstruction_vanish (hp : T.p = quotient i) :
    obstructionOnTotal i T M C = 0 ↔ Lifts i M C := by
  refine (boundary_vanish (T.overLine M) (T.p ≫ imageArrow i M C)).trans ?_
  exact exists_congr (reduction_iff i T M C hp)

variable [IsClosedImmersion i] [IsIntegral Y]

theorem obstruction_zero (hp : T.p = quotient i) (acy : Acyclic Y) :
    restrictedObstruction i T M C = 0 ↔ Lifts i M C := by
  exact (map_eq_zero_iff (ambientIso i T M C hp acy)
    (ambientIso i T M C hp acy).injective).trans (obstruction_vanish i T M C hp)

theorem splitting (hp : T.p = quotient i) (acy : Acyclic Y) :
    ∃ (a : unitLine C.ideal.subscheme ⟶ actualConormal i M C)
      (b : actualConormal i M C ⟶ conormal C.ideal)
      (z : a ≫ b = 0) (s : (ShortComplex.mk a b z).ShortExact),
      (∀ R : C.rows, (∃! e, (show C.rows from ⟨_,a,b,z,s⟩).Fixed R e) ↔
        restrictedObstruction i T M C = C.cls R) ∧
      ((∃! r : conormal C.ideal ⟶ actualConormal i M C, r ≫ b = 𝟙 _) ↔ Lifts i M C) := by
  obtain ⟨_,a,b,z,s,_,_,e⟩ := embedded i T M C hp
  let S : C.rows := ⟨_,a,b,z,s⟩
  refine ⟨a,b,z,s,fun R => ?_,?_⟩
  · exact (classify_rigid C.cartier C.rigid S R).trans (congrArg (· = C.cls R) e.symm).to_iff
  · exact (unique_lift C.cartier C.rigid S).trans
      ((congrArg (· = 0) e.symm).to_iff.trans (obstruction_zero i T M C hp acy))

end
end EPI.ActualNormalConnecting.Realized
