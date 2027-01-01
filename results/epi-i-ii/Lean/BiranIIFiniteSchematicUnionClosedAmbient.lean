import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! A schematic union proved on a closed ambient scheme already holds in the closed fibre.
The input ideal equality is tested on the same composite arrows, not newly chosen subschemes. -/
namespace BiranII.FiniteSchematicUnionClosedAmbient
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe u w

theorem schematic_union_inside_closed_ambient
    {σ : Type w} {Z X : Scheme.{u}} (m : Z ⟶ X) [IsClosedImmersion m]
    (P : σ → Scheme.{u}) (q : ∀ i, P i ⟶ Z)
    (h : (⨅ i, (q i ≫ m).ker) = m.ker) :
    (⨅ i, (q i).ker) = (⊥ : Z.IdealSheafData) := by
  let J : Z.IdealSheafData := ⨅ i, (q i).ker
  have hJ : J.map m = m.ker := by
    change (⨅ i, (q i).ker).map m = m.ker
    calc
      _ = ⨅ i, ((q i).ker).map m := (Scheme.IdealSheafData.map_gc m).u_iInf
      _ = m.ker := by simpa only [← Scheme.Hom.ker_comp] using h
  have hk : (J.subschemeι ≫ m).ker = m.ker := hJ
  let _ : IsClosedImmersion (J.subschemeι ≫ m) := inferInstance
  let _ : IsIso J.subschemeι :=
    IsClosedImmersion.isIso_of_ker_eq (J.subschemeι ≫ m) m J.subschemeι rfl hk
  exact J.ker_subschemeι.symm.trans (Scheme.Hom.ker_eq_bot_of_isIso J.subschemeι)

/-- The flat map here is the map from the original coefficient field, not parameter specialization. -/
theorem coefficient_field_specMap_flat
    {k : Type u} [Field k] (K : CommRingCat.{u}) (g : CommRingCat.of k ⟶ K) :
    Flat (Spec.map g) := by
  apply Flat.SpecMap_iff.mpr
  change (g.hom : k →+* K).Flat
  let _ : Algebra k K := g.hom.toAlgebra
  change Module.Flat k K
  infer_instance

end
end BiranII.FiniteSchematicUnionClosedAmbient
