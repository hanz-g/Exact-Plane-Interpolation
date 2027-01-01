import EPIPaperICommonMotionDualComponents094
import EPIPaperICommonNestedMarkedPlane094
import EPIPaperICommonMotionEulerSequence094

/-! I 2.6. Pulled-back plane tangent fields have no higher cohomology. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent EPI.Incidence.NormalDirections.Nested
open CategoryTheory.Limits
open scoped AlgebraicGeometry Classical
universe u
variable {X Y : Scheme.{u}} {A B C : X.Modules}
open TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff)
open TauCeti.AlgebraicGeometry.BlowupTower

section
/-! Paper I, Proposition 2.6. Positive twists acyclic on every regular point tower. -/
variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ}
variable (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
  (hT : IsRegularPointTower _ T)
  [X.Over (Spec (.of K))] [T.toBase.IsOver (Spec (.of K))]

omit [X.Over (Spec (.of K))] in
theorem pull_twist_dual (π : X ⟶ (Proj (homogeneousSubmodule K V))) (e : ℤ) :
    Nonempty (functional ((Scheme.Modules.pullback π).obj (twistingSheaf (homogeneousSubmodule K V) e)) ≅
      (Scheme.Modules.pullback π).obj (twistingSheaf (homogeneousSubmodule K V) (-e))) := by
  let L (d : ℤ) : InvertibleSheaf (Proj (homogeneousSubmodule K V)) := ⟨twistingSheaf (homogeneousSubmodule K V) d, inferInstance⟩
  change Nonempty (((InvertibleSheaf.pullback π).obj (L e)).dual.obj ≅
    ((InvertibleSheaf.pullback π).obj (L (-e))).obj)
  rw [← mk_eq_mk_iff,← LineBundleClass.inv_mk,← LineBundleClass.pullback_mk,
    ← LineBundleClass.pullback_mk,← LineBundleClass.pullback_inv]
  apply congrArg (LineBundleClass.pullback π)
  unfold L
  rw [lineBundleClass_twistingSheaf_eq_zpow,lineBundleClass_twistingSheaf_eq_zpow K V (-e),
    zpow_neg]

include hT in
theorem tower_pull_acyclic (hV : Module.finrank K V = 3) (d : ℕ) :
    Subsingleton (Cohomology
      (functional ((Scheme.Modules.pullback T.toBase).obj (twistingSheaf (homogeneousSubmodule K V) (-1)))) (d+1)) := by
  have := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=K) (by omega)
  obtain ⟨i⟩ := pull_twist_dual T.toBase (-1)
  refine (Scheme.Modules.subsingleton_cohomology_congr i (d+1)).mpr ?_
  let L : InvertibleSheaf (Proj (homogeneousSubmodule K V)) := ⟨twistingSheaf (homogeneousSubmodule K V) (-(-1)),inferInstance⟩
  let F : FiniteLocallyFreeSheaf (Proj (homogeneousSubmodule K V)) := ⟨L.obj,inferInstance,inferInstance⟩
  obtain ⟨e⟩ := IsRegularPointTower.nonempty_cohomologyLinearEquiv_pullback K hT F (d+1)
  have z : Subsingleton (Cohomology F.obj (d+1)) :=
    Module.Basis.subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (Module.finBasisOfFinrankEq K V hV) (by simp) (by omega)
  exact ⟨fun x y => e.symm.injective (z.elim _ _)⟩
end

section
/-! Paper I, Proposition 2.6. Vanishing from a row with trivial quotient. -/
theorem dual_of_unit_line {L : X.Modules} (e : L ≅ 𝟙_ X.Modules) :
    Nonempty (functional L ≅ 𝟙_ X.Modules) := by
  have u := (InvertibleSheaf.trivialObjIsoUnit X)
  let W := InvertibleSheaf.trivial X
  let P := e ≪≫ u.symm
  let a : functional L ≅ functional W.obj :=
    ⟨transposeMap P.inv,transposeMap P.hom,by rw [← transpose_comp,P.hom_inv_id,transpose_id],
      by rw [← transpose_comp,P.inv_hom_id,transpose_id]⟩
  have h : mk W.dual = mk W := by
    rw [← LineBundleClass.inv_mk]
    simp [W,LineBundleClass.mk_trivial]
  obtain ⟨t⟩ := mk_eq_mk_iff.mp h
  exact ⟨a ≪≫ t ≪≫ u⟩

theorem unit_projective {L : X.Modules} (e : L ≅ 𝟙_ X.Modules) (x : X) :
    Module.Projective (X.presheaf.stalk x) (L.presheaf.stalk x) := by
  let v := e.inv.stalkₗ x
  have hv : Function.Bijective v :=
    ⟨e.inv.stalkₗ_injective_of_mono x,e.inv.stalkₗ_surjective_of_epi x⟩
  exact Module.Projective.of_equiv
    ((unitStalkLinearEquiv x).trans (LinearEquiv.ofBijective v hv))

theorem dual_quotient_vanish (P : ExtRow A B) [P.E.IsFinitePresentation]
    [A.IsFinitePresentation] (e : B ≅ 𝟙_ X.Modules) (z : Acyclic X) (d : ℕ)
    (middle : Subsingleton (Cohomology (functional P.E) (d+1))) :
    Subsingleton (Cohomology (functional A) (d+1)) := by
  have : ∀ x : X, Module.Projective (X.presheaf.stalk x) (B.presheaf.stalk x) :=
    unit_projective e
  obtain ⟨t⟩ := dual_of_unit_line e
  have hi := (Scheme.Modules.subsingleton_cohomology_congr t ((d+1)+1)).mpr (z (d+1))
  have s := cohomologyMap_surjective (dual_row P) (d+1) ((d+1)+1) rfl hi
  refine ⟨fun x y => ?_⟩
  obtain ⟨v,rfl⟩ := s x
  obtain ⟨w,rfl⟩ := s y
  rw [middle.elim v w]
end

section
/-! Paper I, Proposition 2.6. Dualizing a direct sum presentation after pullback. -/
/-- Pullback keeps the Euler row left exact because its quotient is a
line. Positivity of the dual of each summand suffices after dualizing. -/
theorem pulled_vanish (K : Type u) [Field K] [Y.Over (Spec (.of K))]
    (π : Y ⟶ X) (z : Acyclic Y) {ι : Type*} [Fintype ι]
    (F : ι → X.Modules) [HasBiproduct F] (f : A ⟶ ⨁ F)
    (g : ⨁ F ⟶ 𝟙_ X.Modules)
    (s : ∃ t : f ≫ g = 0, (ShortComplex.mk f g t).ShortExact)
    [((Scheme.Modules.pullback π).obj A).IsFinitePresentation]
    [((Scheme.Modules.pullback π).obj (⨁ F)).IsFinitePresentation]
    (d : ℕ) (h : ∀ i, Subsingleton
      (Cohomology (functional ((Scheme.Modules.pullback π).obj (F i))) (d+1))) :
    Subsingleton (Cohomology (functional ((Scheme.Modules.pullback π).obj A)) (d+1)) := by
  obtain ⟨t,ht⟩ := s
  let P : ExtRow A (unitLine X) := ⟨⨁ F,f,g,t,ht⟩
  let G := Scheme.Modules.pullback π
  let S := P.sc.map G
  let Q : ExtRow (G.obj A) (G.obj (unitLine X)) :=
    ⟨G.obj (⨁ F), G.map f, G.map g, S.zero, pull_exact P π⟩
  have : Q.E.IsFinitePresentation := inferInstanceAs ((G.obj (⨁ F)).IsFinitePresentation)
  exact dual_quotient_vanish Q (pullbackObjUnitIso π) z d (sum_dual_vanish K π F (d+1) h)
end

section
/-! Paper I, Proposition 2.6. Higher cohomology of the ambient vector fields on a plane tower. -/
variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ}
variable (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
  (hT : IsRegularPointTower _ T)
  [X.Over (Spec (.of K))] [T.toBase.IsOver (Spec (.of K))]

include hT in
/-- Sections of the pulled-back tangent bundle have no higher cohomology.
The centers need not be disjoint here. -/
theorem plane_fields (hV : Module.finrank K V = 3) (d : ℕ) :
    Subsingleton (Cohomology
      (functional ((Scheme.Modules.pullback T.toBase).obj (((Proj (homogeneousSubmodule K V))).relativeDifferentials K)))
      (d+1)) := by
  have := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=K) (by omega)
  have : SmoothOfRelativeDimension 2 ((Proj (homogeneousSubmodule K V)) ↘ Spec (.of K)) := by
    change SmoothOfRelativeDimension 2 (projToSpec K V)
    simpa using smoothOfRelativeDimension_projToSpec K (Module.finBasisOfFinrankEq K V hV)
  let b : Module.Basis (Fin (2+1)) K V := Module.finBasisOfFinrankEq K V hV
  let F : Fin (2+1) → ((Proj (homogeneousSubmodule K V))).Modules := fun _ => twistingSheaf (homogeneousSubmodule K V) (-1)
  have : ∀ j, (F j).IsFinitePresentation :=
    fun j => inferInstanceAs (twistingSheaf (homogeneousSubmodule K V) (-1)).IsFinitePresentation
  exact pulled_vanish K T.toBase (tower_acyclic K hV T hT) F (eulerI b)
    (eulerP b) (euler_exact b) d (fun _ => tower_pull_acyclic T hT hV d)
end

end
end EPI.Incidence.PlaneMotion
