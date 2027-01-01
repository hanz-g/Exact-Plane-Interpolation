import TauCeti.AlgebraicGeometry.CartierDivisor.IdealSheaf
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Cartier.Inverse
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk

/-! The reverse local unit/order implication for the same effective Cartier
ideal and the given codimension-one point. No full Picard or H0 imports. -/
namespace BiranII.NativeFixedFreeLineWeilRepresentation
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open SchemeWeilDivisor
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- An effective Cartier divisor whose support misses the named actual
codimension-one point has zero Weil coefficient there. This is the
reverse of the already strict native local order implication, using
the same actual local ideal generator. -/
theorem actual_native_cartier_notMem_support_coeff_zero
    {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier) (y : CodimensionOnePoint X)
    (hy : (y : X) ∉ I.support) :
    WeilDivisor.coeff (ofEffectiveCartier hI).toWeilDivisor y = 0 := by
  obtain ⟨U,hyU,a,ha,hUa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI (y : X)
  let : Nonempty U.val := ⟨⟨(y : X),hyU⟩⟩
  have ha0 : a ≠ 0 := ha.isLeftRegular.ne_zero
  have hfnz : X.germToFunctionField U.val a ≠ 0 :=
    (map_ne_zero_iff _ (X.germToFunctionField_injective U.val)).mpr ha0
  let f : X.functionFieldˣ := Units.mk0 (X.germToFunctionField U.val a) hfnz
  let b : X.presheaf.stalk (y : X) := X.presheaf.germ U.val (y : X) hyU a
  have hb : b ≠ 0 := by
    intro hz
    apply hfnz
    rw [← X.algebraMap_germ_eq_germToFunctionField hyU a,
      show X.presheaf.germ U.val (y : X) hyU a = 0 from hz,map_zero]
  have hTop : I.stalkIdeal (y : X) = ⊤ := by
    by_contra h
    exact hy ((I.mem_support_iff_stalkIdeal_ne_top (y : X)).mpr h)
  have hSpan : Ideal.span {b} = ⊤ := by
    rw [I.stalkIdeal_eq_map U (y : X) hyU,hUa,Ideal.map_span,Set.image_singleton] at hTop
    exact hTop
  have hUnit : IsUnit b := Ideal.span_singleton_eq_top.mp hSpan
  have hOrd : X.ord (algebraMap (X.presheaf.stalk (y : X)) X.functionField b) (y : X) = 0 := by
    apply (Scheme.ord_algebraMap_stalk_eq_zero_iff y.property specializes_rfl hb).mpr
    simpa only [TopCat.Presheaf.stalkSpecializes_refl,CommRingCat.hom_id,Ideal.comap_id,
      IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,not_not] using hUnit
  have he := (ofEffectiveCartier hI).coeff_toWeilDivisor_eq_ord y hyU f
    (ofEffectiveCartier_restrict hI U ha hUa rfl).symm
  rw [Units.val_mk0,← X.algebraMap_germ_eq_germToFunctionField hyU a] at he
  exact he.trans hOrd

end
end BiranII.NativeFixedFreeLineWeilRepresentation
