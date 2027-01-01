import EPINativeScalarPrimePullback
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-! Multiplicity one of a native Cartier prime means that the actual
local uniformizer stays a uniformizer. This preserves the integral
order of every rational function, including poles, on the same
codimension-one point. The local theorem does not require the ground
field to be algebraically closed. -/
namespace EPI.NativeScalarPrimeOrder
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- The actual map of the two codimension-one stalks and its compatible
function-field map preserve orders when the extended maximal ideal
is the actual target maximal ideal. -/
theorem actual_native_prime_order_of_maximalIdeal_map
    {X X' : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormalScheme X] [IsNormalScheme X']
    (g : X' ⟶ X) [IsDominant g] (z : X')
    (hz : Order.coheight z = 1) (hg : Order.coheight (g z) = 1)
    (hMax : (IsLocalRing.maximalIdeal (X.presheaf.stalk (g z))).map
      (g.stalkMap z).hom = IsLocalRing.maximalIdeal (X'.presheaf.stalk z))
    (f : X.functionField) :
    X'.ord (g.functionFieldMap.hom f) z = X.ord f (g z) := by
  let _ : IsDiscreteValuationRing (X.presheaf.stalk (g z)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk (g z) hg
  let _ : IsDiscreteValuationRing (X'.presheaf.stalk z) :=
    IsNormalScheme.isDiscreteValuationRing_stalk z hz
  let φ : X.presheaf.stalk (g z) →+* X'.presheaf.stalk z := (g.stalkMap z).hom
  let ψ : X.functionField →+* X'.functionField := g.functionFieldMap.hom
  change X'.ord (ψ f) z = X.ord f (g z)
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨p,hp⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk (g z))
  have hp' : Irreducible (φ p) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (calc
      _ = (IsLocalRing.maximalIdeal (X.presheaf.stalk (g z))).map φ := hMax.symm
      _ = (Ideal.span {p}).map φ := congrArg (Ideal.map φ) hp.maximalIdeal_eq
      _ = _ := by rw [Ideal.map_span,Set.image_singleton])
  obtain ⟨n,v,hv⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
      (K := X.functionField) hp hf
  let a := algebraMap (X.presheaf.stalk (g z)) X.functionField
  let b := algebraMap (X'.presheaf.stalk z) X'.functionField
  have hF : f = a (v : X.presheaf.stalk (g z)) * (a p) ^ n := by
    simpa only [a,Units.smul_def,Algebra.smul_def] using hv
  have hU : IsUnit (φ (v : X.presheaf.stalk (g z))) := v.isUnit.map φ
  have hMapU : ψ (a (v : X.presheaf.stalk (g z))) =
      b (φ (v : X.presheaf.stalk (g z))) :=
    g.functionFieldMap_algebraMap_stalk z (v : X.presheaf.stalk (g z))
  have hMapP : ψ (a p) = b (φ p) := g.functionFieldMap_algebraMap_stalk z p
  have hF' : ψ f = b (φ (v : X.presheaf.stalk (g z))) * (b (φ p)) ^ n := by
    rw [hF,map_mul,map_zpow₀,hMapU,hMapP]
  have hVN : a (v : X.presheaf.stalk (g z)) ≠ 0 :=
    Scheme.algebraMap_functionField_ne_zero v.isUnit.ne_zero
  have hPN : a p ≠ 0 := Scheme.algebraMap_functionField_ne_zero hp.ne_zero
  have hVN' : b (φ (v : X.presheaf.stalk (g z))) ≠ 0 :=
    Scheme.algebraMap_functionField_ne_zero hU.ne_zero
  have hPN' : b (φ p) ≠ 0 := Scheme.algebraMap_functionField_ne_zero hp'.ne_zero
  have hV0 : X.ord (a (v : X.presheaf.stalk (g z))) (g z) = 0 :=
    Scheme.ord_algebraMap_eq_zero_of_isUnit v.isUnit
  have hV0' : X'.ord (b (φ (v : X.presheaf.stalk (g z)))) z = 0 :=
    Scheme.ord_algebraMap_eq_zero_of_isUnit hU
  have hPord : X.ord ((a p)^n) (g z) = n :=
    Scheme.ord_zpow_algebraMap_irreducible hp n
  have hPord' : X'.ord ((b (φ p))^n) z = n :=
    Scheme.ord_zpow_algebraMap_irreducible hp' n
  calc
    _ = X'.ord (b (φ (v : X.presheaf.stalk (g z))) * (b (φ p))^n) z :=
      congrArg (fun r : X'.functionField => X'.ord r z) hF'
    _ = n := by rw [Scheme.ord_mul hVN' (zpow_ne_zero n hPN'),hV0',hPord',zero_add]
    _ = X.ord (a (v : X.presheaf.stalk (g z)) * (a p)^n) (g z) := by
      rw [Scheme.ord_mul hVN (zpow_ne_zero n hPN),hV0,hPord,zero_add]
    _ = _ := congrArg (fun r : X.functionField => X.ord r (g z)) hF.symm

/-- On the actual Cartesian scalar extension, every prime above the
given original prime is the unique reduced pullback prime of the
multiplicity-one theorem. No independently chosen point or rational
coordinate map enters this order identity. -/
theorem actual_native_scalar_prime_order
    {k L : Type u} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    {X X' : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral X'] [IsLocallyNoetherian X']
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ x : X', UniqueFactorizationMonoid (X'.presheaf.stalk x)]
    (π : X ⟶ Spec (CommRingCat.of k)) (π' : X' ⟶ Spec (CommRingCat.of L))
    (g : X' ⟶ X)
    (H : IsPullback g π' π (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (η : CodimensionOnePoint X) :
    let _ : GeometricallyIntegral g :=
      (NativeScalarPrimePullback.actual_native_integral_scalar_basechange π π' g H).1
    ∀ ξ : CodimensionOnePoint X', g (ξ : X') = (η : X) →
      ∀ f : X.functionField, X'.ord (g.functionFieldMap.hom f) (ξ : X') = X.ord f (η : X) := by
  intro hGI ξ hξ f
  let _ : GeometricallyIntegral g := hGI
  let _ : IsNormalScheme X := IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  let _ : IsNormalScheme X' := IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  obtain ⟨_,z,_,hπ,_,_,hMax,_,hUnique⟩ :=
    NativeScalarPrimePullback.actual_native_scalar_prime_pullback π π' g H η
  have hz : ξ = z := (hUnique ξ).mp hξ
  subst ξ
  have hc : Order.coheight (g (z : X')) = 1 := by
    rw [hπ]
    exact η.property
  exact (actual_native_prime_order_of_maximalIdeal_map g (z : X') z.property hc hMax f).trans
    (congrArg (X.ord f) hπ)

end
end EPI.NativeScalarPrimeOrder
