import EPIExtensionEvaluation
import TauCeti.AlgebraicGeometry.Cohomology.Pullback

/-! The boundary of a section can be computed by first changing the
quotient to the unit, then mapping the resulting pullback to a second
short exact sequence. The inverse image need not be exact. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y : Scheme.{u}} {A B Q : X.Modules}

def element (a : unitLine X ⟶ Q) : Cohomology Q 0 :=
  (cohomologyZeroEquiv Q).symm (Q.unitHomEquivTop a)

theorem map_element (a : unitLine X ⟶ B) (f : B ⟶ Q) :
    cohomologyMap f 0 (element a) = element (a ≫ f) := by
  apply (cohomologyZeroEquiv Q).injective
  refine (cohomologyZeroEquiv_naturality f (element a)).trans ?_
  refine Eq.trans ?_ ((cohomologyZeroEquiv Q).apply_symm_apply _).symm
  refine Eq.trans ?_ (unitHomEquivTop_comp _ a f).symm
  exact congrArg (fun x => f.app ⊤ x) ((cohomologyZeroEquiv _).apply_symm_apply _)

variable (g : Y ⟶ X)

theorem pull_element (a : unitLine X ⟶ Q) :
    g.cohomologyPullback Q 0 (element a) =
      element ((pullbackObjUnitIso g).inv ≫ (pullback g).map a) := by
  apply (cohomologyZeroEquiv _).injective
  refine (g.cohomologyZeroEquiv_cohomologyPullback Q (element a)).trans ?_
  refine Eq.trans ?_ ((cohomologyZeroEquiv _).apply_symm_apply _).symm
  refine (congrArg (g.pullbackSections Q ⊤)
    ((cohomologyZeroEquiv Q).apply_symm_apply (Q.unitHomEquivTop a))).trans ?_
  apply ((pullback g).obj Q).unitHomEquivTop.symm_apply_eq.mp
  exact (unitHomEquivTop_symm_pullbackSections g Q (Q.unitHomEquivTop a)).trans
    (congrArg (fun t => (pullbackObjUnitIso g).inv ≫ (pullback g).map t)
      (Q.unitHomEquivTop.symm_apply_apply a))

theorem pull_one {M : Y.Modules} (b : unitLine Y ⟶ M) :
    cohomologyMap ((pullbackObjUnitIso g).hom ≫ b) 0
      (g.cohomologyPullback (unitLine X) 0 (element (𝟙 (unitLine X)))) =
      element b := by
  rw [pull_element,map_element]
  apply congrArg element
  rw [(pullback g).map_id (unitLine X)]
  exact (congrArg (· ≫ ((pullbackObjUnitIso g).hom ≫ b))
    (Category.comp_id (pullbackObjUnitIso g).inv)).trans
    ((pullbackObjUnitIso g).inv_hom_id_assoc b)

variable (D : ExtRow A Q) (a : unitLine X ⟶ Q)

theorem change_source :
    cohomologyδ (D.along a).short 0 1 rfl (element (𝟙 (unitLine X))) =
      cohomologyδ D.short 0 1 rfl (element a) := by
  let φ : (D.along a).sc ⟶ D.sc := ShortComplex.homMk (𝟙 A) (Limits.pullback.fst _ _) a
    ((Category.id_comp D.i).trans (D.into_fst a).symm) Limits.pullback.condition
  have h := cohomologyδ_naturality (D.along a).short D.short φ 0 1 rfl
    (element (𝟙 (unitLine X)))
  change cohomologyMap (𝟙 A) 1 _ =
    cohomologyδ D.short 0 1 rfl (cohomologyMap a 0 (element (𝟙 (unitLine X)))) at h
  rw [cohomologyMap_id,map_element,Category.id_comp] at h
  exact h

theorem through_section {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    (φ : (D.along a).sc.map (pullback g) ⟶ S)
    (b : unitLine Y ⟶ S.X₃) (hp : φ.τ₃ = (pullbackObjUnitIso g).hom ≫ b) :
    cohomologyMap φ.τ₁ 1
      (g.cohomologyPullback A 1 (cohomologyδ D.short 0 1 rfl (element a))) =
      cohomologyδ hS 0 1 rfl (element b) := by
  rw [← change_source D a]
  refine (g.cohomologyMap_cohomologyPullback_cohomologyδ
    (D.along a).short hS φ rfl (element (𝟙 (unitLine X)))).trans ?_
  exact congrArg (cohomologyδ hS 0 1 rfl)
    ((congrArg (fun p => cohomologyMap p 0
      (g.cohomologyPullback (unitLine X) 0 (element (𝟙 (unitLine X))))) hp).trans
      (pull_one g b))

end
end EPI.ExtRow
