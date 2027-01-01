import EPINativeScalarBoundaryPolynomialBasis
import EPINativeCartierWeilNormalComparison
import TauCeti.AlgebraicGeometry.CartierDivisor.Excision

/-! A scalar factor with the actual original boundary orders and the
unique actual affine prime of multiplicity one is a section of the
same scalar extension of the descended signed divisor. This is a
native Weil-divisor equality and literal rational section, not an
assumption of effectivity on the descended original divisor. The
scalar prime roster is the very roster of the complete scalar basis. -/
namespace EPI.NativeScalarFactorMember
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry SchemeWeilDivisor Scheme.CartierDivisor
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.NativeCartierRationalSectionBasis
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
attribute [local instance] IsNormalScheme.of_uniqueFactorizationMonoid_stalk
local instance nativeFactorCodimOneDVR (y : CodimensionOnePoint Y) :
    IsDiscreteValuationRing (Y.presheaf.stalk (y : Y)) :=
  IsNormalScheme.isDiscreteValuationRing_stalk _ y.property

/-- Exhaustion of the actual scalar boundary gives the multiplicity-one
prime member and its literal scalar Cartier section. The signed original
C need not be effective; only its actual off-boundary coefficients vanish.
The supplied original-prime orders and unique affine prime orders come
from the native Galois and same-e affine prime proofs, respectively. -/
theorem actual_native_scalar_factor_member
    (L : Type u) [Field L] [Y.Over (Spec (CommRingCat.of L))] [Nonempty (⊤ : Y.Opens)]
    (g : Y ⟶ X) (p : CodimensionOnePoint X → CodimensionOnePoint Y)
    (hP : ∀ η : CodimensionOnePoint X, g (p η : Y) = (η : X))
    (hInj : Function.Injective p)
    (hRange : ∀ ζ : CodimensionOnePoint Y, g (ζ : Y) ≠ genericPoint X ↔ ζ ∈ Set.range p)
    (U : X.Opens) [Nonempty U] (C : SchemeWeilDivisor X)
    (hC : ∀ η : CodimensionOnePoint X, (η : X) ∈ U → WeilDivisor.coeff C η = 0)
    (f : Y.functionField) (hf : f ≠ 0)
    (hBoundary : ∀ η : CodimensionOnePoint X, (η : X) ∉ U →
      WeilDivisor.coeff C η = -Y.ord f (p η : Y))
    (z : CodimensionOnePoint Y) (hz : g (z : Y) ∈ U) (hOrd : Y.ord f (z : Y) = 1)
    (hOther : ∀ ζ : CodimensionOnePoint Y, g (ζ : Y) ∈ U →
      ζ ≠ z → Y.ord f (ζ : Y) = 0) :
    let W := WeilDivisor.pushforward p C
    let D := equivCartierDivisorOfUniqueFactorizationMonoid W
    ∃ a : Y.functionFieldˣ,
      (a : Y.functionField) = f ∧
      W + (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor (Additive.ofMul a) =
        WeilDivisor.ofPoint z ∧
      weilToLineBundleClassHom Y W = Additive.ofMul (LineBundleClass.primeDivisorClass z) ∧
      ∃ t : Γ(D.sheaf,⊤), nativeCartierRationalRead L D t = f := by
  classical
  intro W D
  let a : Y.functionFieldˣ := Units.mk0 f hf
  have hOn (ζ : CodimensionOnePoint Y) (hζ : g (ζ : Y) ∈ U) :
      WeilDivisor.coeff W ζ = 0 := by
    by_cases hR : ζ ∈ Set.range p
    · obtain ⟨η,rfl⟩ := hR
      have hη : (η : X) ∈ U := by
        rw [← hP η]
        exact hζ
      exact (WeilDivisor.coeff_pushforward_of_injective hInj C η).trans (hC η hη)
    · change WeilDivisor.coeff (WeilDivisor.pushforward p C) ζ = 0
      rw [WeilDivisor.coeff_eq_apply,WeilDivisor.pushforward_apply]
      exact Finsupp.mapDomain_of_notMem_range C ζ hR
  have hOff (ζ : CodimensionOnePoint Y) (hζ : g (ζ : Y) ∉ U) :
      WeilDivisor.coeff W ζ + Y.ord f (ζ : Y) = 0 := by
    have hGeneric : genericPoint X ∈ U :=
      TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U
    have hNotGen : g (ζ : Y) ≠ genericPoint X := by
      intro he
      apply hζ
      rw [he]
      exact hGeneric
    obtain ⟨η,rfl⟩ := (hRange ζ).mp hNotGen
    have hη : (η : X) ∉ U := by
      rw [← hP η]
      exact hζ
    change WeilDivisor.coeff (WeilDivisor.pushforward p C) (p η) +
      Y.ord f (p η : Y) = 0
    rw [WeilDivisor.coeff_pushforward_of_injective hInj C η,hBoundary η hη]
    exact neg_add_cancel _
  have hEq : W + (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor (Additive.ofMul a) =
      WeilDivisor.ofPoint z := by
    apply WeilDivisor.ext
    intro ζ
    rw [WeilDivisor.coeff_add,SchemeWeilDivisor.coeff_principalDivisor]
    change WeilDivisor.coeff W ζ + Y.ord f (ζ : Y) = WeilDivisor.coeff (WeilDivisor.ofPoint z) ζ
    by_cases hζ : g (ζ : Y) ∈ U
    · rw [hOn ζ hζ,zero_add]
      by_cases he : ζ = z
      · subst ζ
        rw [WeilDivisor.coeff_ofPoint_self]
        exact hOrd
      · rw [WeilDivisor.coeff_ofPoint_of_ne he]
        exact hOther ζ hζ he
    · have he : ζ ≠ z := fun h => hζ (h.symm ▸ hz)
      rw [WeilDivisor.coeff_ofPoint_of_ne he]
      exact hOff ζ hζ
  have hClass := congrArg (weilToLineBundleClassHom Y) hEq
  rw [map_add,weilToLineBundleClassHom_principalDivisor,add_zero,
    LineBundleClass.weilToLineBundleClassHom_ofPoint] at hClass
  have hEff : 0 ≤ W + (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor (Additive.ofMul a) := by
    rw [hEq]
    exact WeilDivisor.ofPoint_nonneg z
  have hLower := (SchemeWeilDivisor.add_principalDivisor_nonneg_iff W (Additive.ofMul a)).mp hEff
  let s : Γ(TauCeti.AlgebraicGeometry.Scheme.rationalFunctions Y,⊤) := (Scheme.rationalFunctionsEquiv (⊤ : Y.Opens)).symm f
  have hsRead : Scheme.rationalFunctionsEquiv (⊤ : Y.Opens) s = f :=
    (Scheme.rationalFunctionsEquiv (⊤ : Y.Opens)).apply_symm_apply _
  have hsW : s ∈ SchemeWeilDivisor.sections W ⊤ := by
    apply SchemeWeilDivisor.mem_sections_iff.mpr
    right
    intro ζ _
    rw [hsRead]
    exact hLower ζ
  have hD : D.toWeilDivisor = W :=
    toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid W
  have hsD : s ∈ D.sections ⊤ := by
    rw [D.actual_sections_eq_toWeilDivisor_normal ⊤,hD]
    exact hsW
  refine ⟨a,rfl,hEq,hClass,sectionMk s hsD,?_⟩
  rw [actual_native_cartier_rational_read_apply,Scheme.CartierDivisor.sheafι_app_sectionMk]
  exact hsRead

end
end EPI.NativeScalarFactorMember
