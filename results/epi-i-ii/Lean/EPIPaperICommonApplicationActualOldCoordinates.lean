import EPIPaperITangentSections
import EPIPaperIRulingMaps

/-! Every ground-field point of the original direction line is the genuine polynomial evaluation in one of the two marked charts. -/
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

theorem polynomial_parameter (h : b ≫ LineScheme.structureMap K (Polynomial K) = 𝟙 _) :
    ∃ x : K, valueAt x = b := by
  obtain ⟨f,rfl⟩ := RulingPoint.reverse b
  have c : f.comp (algebraMap K (Polynomial K)) = RingHom.id K := by
    apply RulingPoint.faithful
    rw [← RulingPoint.compose]
    exact h.trans (Spec.map_id _).symm
  refine ⟨f Polynomial.X,congrArg ofRing ?_⟩
  apply Polynomial.ringHom_ext
  · intro a
    exact Polynomial.eval_C.trans (DFunLike.congr_fun c a).symm
  exact Polynomial.eval_X

theorem direction_chart (h : P ≫ ground K 1 = 𝟙 _) :
    ∃ (i : Fin 2) (x : K), rationalAt i x = P := by
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ((ProjCoordinates.open_union K 1).ge
    (Set.mem_univ (P (IsLocalRing.closedPoint K))))
  let c := ProjCoordinates.standard K i
  have hc : Set.range P ⊆ Set.range c := by
    rintro _ ⟨y,rfl⟩
    rw [Subsingleton.elim (α:=PrimeSpectrum K) y (IsLocalRing.closedPoint K)]
    change _ ∈ (ProjCoordinates.standard K i).opensRange
    rw [ProjCoordinates.standard_range]
    exact hi
  let f := IsOpenImmersion.lift c P hc
  have g : f ≫ c = P := IsOpenImmersion.lift_fac _ _ _
  have s : f ≫ LineScheme.structureMap K (Polynomial K) = 𝟙 _ := by
    rw [← ProjCoordinates.standard_base K i,← Category.assoc,g,h]
  obtain ⟨x,e⟩ := polynomial_parameter s
  exact ⟨i,x,by rw [rationalAt,e,g]⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
