import EPIPaperICommonApplicationActualOldCoordinates
import EPIPaperIRulingInfinity

/-! The same representative computes the kernel and its incidence with every linear form. Disjointness forces both labelled determinants to be nonzero. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies (SpecOf)
open EPI.Incidence.Coble.ProjCoordinates (space ground)
open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.Incidence.Coble.MarkLine (linear rationalAt valueAt)
open EPI.Incidence.Coble.PlaneBlowup (ray ray_eq ray_rev)
open EPI.Incidence.Image
open Scheme.IdealSheafData
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {P : SpecOf K ⟶ space K 1}
    {b : SpecOf K ⟶ SpecOf (Polynomial K)}

theorem direction_vector (h : P ≫ ground K 1 = 𝟙 _) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ P.ker = linear v ∧
      ∀ w : Fin 2 → K, (linear w).comap P = Hypersurface.principal (wedge v w) := by
  obtain ⟨i,x,rfl⟩ := direction_chart h
  have u : ray i x i ≠ 0 := by rw [ray_eq];exact one_ne_zero
  refine ⟨ray i x,fun t => u (congrFun t i),
    ?_,fun w => MarkLine.evaluation i x w⟩
  rw [MarkLine.section_ideal i u,ray_rev,ray_eq,div_one]

theorem direction_outside (h : P ≫ ground K 1 = 𝟙 _) (d : Bool → Fin 2 → K)
    (f : ∀ b, P.ker ⊔ linear (d b) = ⊤) :
    ∃ v : Fin 2 → K, P.ker = linear v ∧ ∀ b, wedge v (d b) ≠ 0 := by
  obtain ⟨v,_,e,u⟩ := direction_vector h
  refine ⟨v,e,fun b y => ?_⟩
  have z := congrArg (fun H : (space K 1).IdealSheafData => H.comap P) (f b)
  rw [comap_sup,Scheme.Hom.comap_ker_self,bot_sup_eq,u,y,comap_top] at z
  have k : Hypersurface.principal (1 : K) = ⊥ :=
    (ModifiedCentre.unit_ideal isUnit_one).trans (z.symm.trans ((RulingPoint.principal_bot _).mpr rfl))
  exact one_ne_zero ((RulingPoint.principal_bot _).mp k)

end
end EPI.Incidence.Coble.TwoWeights.Applications
