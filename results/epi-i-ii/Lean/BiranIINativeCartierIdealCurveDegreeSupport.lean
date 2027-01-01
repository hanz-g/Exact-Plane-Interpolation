import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-! Positive degree of the IDEAL class O(-D) on an actual integral
curve forces the whole curve into the effective Cartier support.
Disjointness gives degree zero. This exact sign/support implication
is used on the pairwise disjoint labelled exceptional divisors in
strict-old Prop2.1, without assuming any curve classification. -/
namespace BiranII.NativeCartierIdealCurveDegreeSupport
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
theorem actual_native_cartier_ideal_curve_degree_support
    (k : Type u) [Field k] {C X : Scheme.{u}} [IsIntegral C]
    [C.Over (Spec (CommRingCat.of k))]
    [IsProper (C ↘ Spec (CommRingCat.of k))]
    [RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of k))]
    (f : C ⟶ X) (I : X.IdealSheafData) (hI : I.IsEffectiveCartier) :
    (0 < intersectionNumber k f (mk hI.toInvertibleSheaf) →
      Set.range f ⊆ (I.support : Set ↥X)) ∧
    (Disjoint (Set.range f) (I.support : Set ↥X) →
      intersectionNumber k f (mk hI.toInvertibleSheaf) = 0) := by
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    ((relativeDimensionLE_iff_of_field (C ↘ Spec (CommRingCat.of k))).mp inferInstance)
  constructor
  · intro hPos
    have hη : f (genericPoint C) ∈ I.support := by
      by_contra hOut
      have hCart := hI.comap_of_isIntegral f hOut
      rw [intersectionNumber_mk_toInvertibleSheaf k f hI hCart default] at hPos
      exact not_lt_of_ge (neg_nonpos.mpr (Int.natCast_nonneg _)) hPos
    rintro _ ⟨x,rfl⟩
    exact (genericPoint_specializes x).mem_closed (I.support.isClosed.preimage f.continuous) hη
  · intro hDisj
    have hOut : f (genericPoint C) ∉ I.support :=
      fun h => Set.disjoint_left.mp hDisj ⟨genericPoint C,rfl⟩ h
    have hCart := hI.comap_of_isIntegral f hOut
    have hNN := intersectionNumber_inv_mk_toInvertibleSheaf_nonneg k f hI hCart
    have hNotPos : ¬ 0 < intersectionNumber k f (mk hI.toInvertibleSheaf)⁻¹ := by
      intro hPos
      obtain ⟨x,hx⟩ := (intersectionNumber_inv_mk_toInvertibleSheaf_pos_iff k f hI hCart).mp hPos
      exact Set.disjoint_left.mp hDisj ⟨x,rfl⟩ hx
    have hZero : intersectionNumber k f (mk hI.toInvertibleSheaf)⁻¹ = 0 :=
      le_antisymm (le_of_not_gt hNotPos) hNN
    rw [intersectionNumber_inv_of_isIntegral] at hZero
    omega

end
end BiranII.NativeCartierIdealCurveDegreeSupport
