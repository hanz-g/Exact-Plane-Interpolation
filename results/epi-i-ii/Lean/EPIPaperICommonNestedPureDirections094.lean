import EPIPaperICommonNestedLiftCriterion094
import EPIEllipticExtensionOneDimensional
import EPIEllipticExtensionQuotientFromMark
import EPIPaperICommonNormalDirectionsExtensions093

/-! I 2.6. Changes of quotient and the pure-coordinate criterion for a family of extensions. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent
open EPI.ExtRow.Thickening
open EPI.Incidence.Coble.NormalPencil
open LineExtension
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Keeping the parameter fixed determines each obstruction class up to a scalar. -/
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
  {A B : X.Modules} {F : X.Modules ≌ X.Modules}
  (s : unitLine X ≅ F.functor.obj B)

theorem line_read (b : Module.finrank K (Cohomology (unitLine X) 0) = 1) (a : B ⟶ B) :
    ∃ t : K, ExtRow.read s a = t • generator s := by
  by_cases z : generator s = 0
  · exact ⟨0,by rw [ExtRow.read,z,map_zero,zero_smul]⟩
  have r : Module.finrank K (Cohomology (F.functor.obj B) 0) = 1 :=
    (cohomologyBaseLinearEquivOfIso K s 0).finrank_eq.symm.trans b
  obtain ⟨c,e⟩ := exists_smul_eq_of_finrank_eq_one r z (ExtRow.read s a)
  exact ⟨c,e.symm⟩

theorem boundary_multiple (b : Module.finrank K (Cohomology (unitLine X) 0) = 1)
    (R S : ExtRow A B) (m : R.E ≅ S.E) (h : R.i ≫ m.hom = S.i) :
    ∃ t : K, ExtRow.boundary s R = t • ExtRow.boundary s S := by
  obtain ⟨a,ha⟩ := descend_mark R S m.hom h
  obtain ⟨t,ht⟩ := line_read s b a
  refine ⟨t, (boundary_natural s R S m.hom a h ha.symm).trans ?_⟩
  rw [← boundary_along]
  exact scaled_class s S ht

theorem class_multiple (I : X.IdealSheafData) (d : I.IsEffectiveCartier)
    (b : Module.finrank K (Cohomology (unitLine I.subscheme) 0) = 1)
    (R S : conormalRows I) (m : R.E ≅ S.E) (h : R.i ≫ m.hom = S.i) :
    ∃ t : K, extensionClass d R = t • extensionClass d S := by
  let L := conormalBundle d
  let F := L.tensorRightDualEquivalence
  obtain ⟨t,ht⟩ := boundary_multiple (F:=F) (trivialization L) b R S m h
  let u : Cohomology (F.functor.obj (unitLine I.subscheme)) 1 ≃ₗ[K]
      Cohomology (normal I) 1 := cohomologyBaseLinearEquivOfIso K (LineExtension.unitor L) 1
  exact ⟨t,(congrArg u ht).trans (u.map_smul _ _)⟩
end

section
/-! Paper I, Proposition 2.6. A change of scale for every direction and curve still preserves simultaneous prescription. -/
variable {k : Type*} [Field k] {V J : Type*} [AddCommGroup V] [Module k V]
  {G : J → Type*} [∀ a, AddCommGroup (G a)] [∀ a, Module k (G a)]

/-- Coordinatewise changes of scale need not be simultaneous or
linear in v. Lift the pure vectors first and add them only afterwards. -/
theorem pure_vectors [Fintype J] (L : V →ₗ[k] ((a : J) → G a)) (E : V → (a : J) → G a)
    (h : ∀ v a, ∃ c : k, c ≠ 0 ∧ E v a = c • L v a)
    (s : Function.Surjective E) :
    Function.Surjective L := by
  classical
  intro y
  have each (a : J) : ∃ w, L w = Pi.single a (y a) := by
    obtain ⟨v,hv⟩ := s (Pi.single a (y a))
    obtain ⟨c,_,e⟩ := h v a
    refine ⟨c • v,?_⟩
    rw [_root_.map_smul]
    funext b
    rw [Pi.smul_apply]
    by_cases eq : b = a
    · subst b
      exact e.symm.trans (congrFun hv a)
    obtain ⟨d,hd,g⟩ := h v b
    have z : d • L v b = 0 :=
      g.symm.trans ((congrFun hv b).trans (Pi.single_eq_of_ne eq _))
    rw [(smul_eq_zero.mp z).resolve_left hd,smul_zero,Pi.single_eq_of_ne eq]
  choose w hw using each
  exact ⟨∑ a, w a,by rw [map_sum];simp only [hw,Finset.univ_sum_single]⟩
end

end
end EPI.Incidence.NormalDirections.Nested
