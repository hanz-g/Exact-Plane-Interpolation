import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk

/-! On the same native factorial integral scheme, absence of a fixed
prime in the actual effective Weil translates means the corresponding
actual Cartier line has a section not vanishing at that codimension-one
point. This is the native non-fixed-prime input for a primitive moving
plane basis, not an assumed linear system condition. -/
namespace EPI.NativeMovingCartierPrimeAvoidance
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry
open SchemeWeilDivisor
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
attribute [local instance] IsNormalScheme.of_uniqueFactorizationMonoid_stalk

omit [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] in
/-- A zero coefficient of the actual Cartier divisor at a codimension-one
point means its effective ideal is the unit ideal at that same stalk. -/
theorem actual_cartier_coeff_zero_notMem_support (I : X.IdealSheafData)
    (hI : I.IsEffectiveCartier) (y : CodimensionOnePoint X)
    (h : WeilDivisor.coeff hI.toCartierDivisor.toWeilDivisor y = 0) :
    (y : X) ∉ I.support := by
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
    rw [← X.algebraMap_germ_eq_germToFunctionField hyU a,show X.presheaf.germ U.val (y : X) hyU a = 0 from hz,map_zero]
  have hOrd : X.ord (algebraMap (X.presheaf.stalk (y : X)) X.functionField b) (y : X) = 0 := by
    have he := hI.toCartierDivisor.coeff_toWeilDivisor_eq_ord y hyU f
      (hI.toCartierDivisor_restrict U ha0 hUa).symm
    rw [h,Units.val_mk0,← X.algebraMap_germ_eq_germToFunctionField hyU a] at he
    exact he.symm
  have hNot := (Scheme.ord_algebraMap_stalk_eq_zero_iff y.property specializes_rfl hb).mp hOrd
  have hUnit : IsUnit b := by
    simpa only [TopCat.Presheaf.stalkSpecializes_refl,CommRingCat.hom_id,Ideal.comap_id,
      IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,not_not] using hNot
  have hTop : I.stalkIdeal (y : X) = ⊤ := by
    rw [I.stalkIdeal_eq_map U (y : X) hyU,hUa,Ideal.map_span,Set.image_singleton]
    exact Ideal.span_singleton_eq_top.mpr hUnit
  exact fun hy => (I.mem_support_iff_stalkIdeal_ne_top (y : X)).mp hy hTop

/-- The actual invertible sheaf of the Cartier divisor attached to the
moving Weil divisor on a locally factorial integral scheme. -/
def actualMovingLine (M : SchemeWeilDivisor X) : InvertibleSheaf X :=
  (equivCartierDivisorOfUniqueFactorizationMonoid M).toInvertibleSheaf

/-- Every codimension-one point of a genuine moving Weil class is
avoided by some actual section of its Cartier line. -/
theorem actual_native_moving_line_no_fixed_codim_one (M : SchemeWeilDivisor X)
    (hMove : ∀ y : CodimensionOnePoint X, ∃ g : Additive X.functionFieldˣ,
      0 ≤ M + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g ∧
      (M + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) y = 0) :
    ∀ y : CodimensionOnePoint X, ∃ s : Γ((actualMovingLine M).obj,⊤),
      (y : X) ∈ (actualMovingLine M).obj.nonvanishingLocus s := by
  intro y
  obtain ⟨g,hEff,hCoeff⟩ := hMove y
  let e : SchemeWeilDivisor X ≃+ Scheme.CartierDivisor X :=
    equivCartierDivisorOfUniqueFactorizationMonoid
  let C := e M
  let D := e (M + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g)
  let L := actualMovingLine M
  have hD : D.IsEffective :=
    (isEffective_equivCartierDivisorOfUniqueFactorizationMonoid_iff _).mpr hEff
  let I := hD.idealSheaf
  let hI : I.IsEffectiveCartier := hD.isEffectiveCartier_idealSheaf
  have heq : D = C + Scheme.principalCartierDivisor X g.toMul :=
    (e.map_add _ _).trans (congrArg (fun t : Scheme.CartierDivisor X => C+t)
      (equivCartierDivisorOfUniqueFactorizationMonoid_principalDivisor g))
  have hClass : D.toLineBundleClass = C.toLineBundleClass := by
    rw [heq,Scheme.CartierDivisor.toLineBundleClass_add,
      Scheme.CartierDivisor.toLineBundleClass_principalCartierDivisor,mul_one]
  have hLine : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ :=
    hD.mk_idealSheaf_eq_inv.trans (congrArg (fun a : LineBundleClass X => a⁻¹) hClass)
  obtain ⟨s,hs⟩ := L.exists_zeroIdealSheaf_eq hI hLine
  have hW : hI.toCartierDivisor.toWeilDivisor =
      M + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g :=
    (congrArg Scheme.CartierDivisor.toWeilDivisor hD.toCartierDivisor_idealSheaf).trans
      (toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid _)
  have hZero : WeilDivisor.coeff hI.toCartierDivisor.toWeilDivisor y = 0 := by
    rw [hW]
    exact hCoeff
  refine ⟨s,(L.notMem_support_zeroIdealSheaf_iff s (y : X)).mp ?_⟩
  rw [hs]
  exact actual_cartier_coeff_zero_notMem_support I hI y hZero

end
end EPI.NativeMovingCartierPrimeAvoidance
