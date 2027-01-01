import EPIRegularCentreAffine
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo

/-! The criterion for a zero-dimensional smooth centre on a smooth surface. -/
namespace EPI.Incidence.Coble.CentreCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingTheory.Sequence reesAlgebra
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry nonZeroDivisors
noncomputable section
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} {I : X.IdealSheafData}


theorem reduced_points {Z : Scheme.{u}} (g : Z ⟶ X) [IsClosedImmersion g]
    (r : ∀ z : Z, IsRegularLocalRing (X.presheaf.stalk (g z)))
    (m : ∀ z : Z, ringKrullDim (X.presheaf.stalk (g z)) = 2)
    (h : ∀ z : Z, IsField (Z.presheaf.stalk z)) : Pairs g.ker := by
  intro x
  by_cases e : x ∈ Set.range g
  · obtain ⟨z,rfl⟩ := e
    have t := IsLocalRing.maximalIdeal_comap (g.stalkMap z).hom
    rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp (h z)] at t
    right
    rw [← g.ker_stalkMap_of_isClosedImmersion z,show RingHom.ker (g.stalkMap z).hom =
      IsLocalRing.maximalIdeal _ from t]
    exact TauCeti.IsRegularLocalRing.exists_regular_pair_maximalIdeal (m z)
  · exact .inl (g.stalkIdeal_ker_eq_top_of_notMem_range e)

theorem smooth_points {K : Type u} [Field K] {Z : Scheme.{u}} [T1Space Z]
    (π : X ⟶ Spec (CommRingCat.of K)) (s : SmoothOfRelativeDimension 2 π)
    (g : Z ⟶ X) [IsClosedImmersion g] [Etale (g ≫ π)] : Pairs g.ker := by
  have d := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq π 2).mp s
  have := d.1
  refine reduced_points g (fun z => isRegularLocalRing_stalk_of_smooth π (g z)) ?_ ?_
  · intro z
    have e : IsClosed {g z} := by
      simpa using g.isClosedEmbedding.isClosedMap {z} isClosed_singleton
    exact d.2 _ e
  · intro z
    have := isRegularLocalRing_stalk_of_smooth (g ≫ π) z
    have f := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq (g ≫ π) 0).mp
      (by infer_instance)
    have : Ring.KrullDimLE 0 (Z.presheaf.stalk z) :=
      Ring.krullDimLE_iff.mpr (f.2 z isClosed_singleton).le
    exact Ring.KrullDimLE.isField_of_isReduced

end
end EPI.Incidence.Coble.CentreCohomology
