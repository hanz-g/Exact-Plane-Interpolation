import EPIPaperICommonApplicationGeometricTraitPoint
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! Two scheme-theoretic point cuts give a section of the original family. The equality of its kernel with the original ideal is retained. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open ActualSecondGeometry
universe u
attribute [local instance 2100] Field.toCommRing
variable {K L : Type u} [Field K] [Field L] [Algebra (FractionRing (PowerSeries K)) L]
    {Y Z X X₀ : Scheme.{u}}
local notation "R₀" => PowerSeries K
variable {π : Y ⟶ Spec (.of (PowerSeries K))}
    {i : X₀ ⟶ Y} {u : X₀ ⟶ Spec (.of K)}
    {q : X ⟶ Y} {v : X ⟶ Spec (.of L)}
    (h₀ : IsPullback i u π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))))) (hη : IsPullback q v π (Spec.map (CommRingCat.ofHom (RingHom.comp (algebraMap (FractionRing (PowerSeries K)) L)
  (algebraMap (PowerSeries K) (FractionRing (PowerSeries K)))))))

include h₀ hη in
theorem lift_zero_point [IsProper π] (I : Y.IdealSheafData)
    (e : IsIso ((I.comap i).subschemeι ≫ u))
    (t : IsIso ((I.comap q).subschemeι ≫ v)) :
    ∃ Q : Spec (.of R₀) ⟶ Y, Q ≫ π = 𝟙 _ ∧ Q.ker = I := by
  let f := I.subschemeι ≫ π
  have : IsProper f := inferInstance
  have : IsIso f := proper_geometric_point f (I.isPullback_subschemeMap_comap π h₀)
    (I.isPullback_subschemeMap_comap π hη)
  exact ⟨inv f ≫ I.subschemeι,(Category.assoc _ _ _).trans (IsIso.inv_hom_id f),
    (Scheme.Hom.ker_comp_of_isIso (inv f) I.subschemeι).trans I.ker_subschemeι⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
