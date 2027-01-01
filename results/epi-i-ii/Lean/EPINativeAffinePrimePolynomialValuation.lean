import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The actual codimension-one point of an irreducible polynomial in an
affine UFD. The point is the actual principal prime; the polynomial
has order one there, and each polynomial it does not divide has order
zero. This is the native local bridge between primitive polynomial
coordinates and Weil coefficients. -/
namespace EPI.NativeAffinePrimePolynomialValuation
open AlgebraicGeometry CategoryTheory Order
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  [UniqueFactorizationMonoid R]

theorem actual_affine_prime_factor_valuation
    (p : R) (hp : Irreducible p) :
    ∃ η : CodimensionOnePoint (Spec (CommRingCat.of R)),
      (show PrimeSpectrum R from (η : Spec (CommRingCat.of R))).asIdeal = Ideal.span {p} ∧
      (Spec (CommRingCat.of R)).ord (algebraMap R (Spec (CommRingCat.of R)).functionField p) η = 1 ∧
      (∀ f : R, ¬ p ∣ f →
        (Spec (CommRingCat.of R)).ord (algebraMap R (Spec (CommRingCat.of R)).functionField f) η = 0) := by
  let X := Spec (CommRingCat.of R)
  let x : ↥(Spec (CommRingCat.of R)) := ⟨Ideal.span {p},(Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime⟩
  have hx : x.asIdeal = Ideal.span {p} := rfl
  have hdim : coheight (show X from x) = 1 :=
    (idealHeight_eq_coheight (CommRingCat.of R) x).symm.trans
      (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hp.ne_zero) hp.not_isUnit)
  let η : CodimensionOnePoint X := ⟨x,hdim⟩
  have hMax : IsLocalRing.maximalIdeal (X.presheaf.stalk (η : X)) =
      Ideal.span {StructureSheaf.toStalk (CommRingCat.of R) x p} :=
    TauCeti.AlgebraicGeometry.StructureSheaf.maximalIdeal_stalk_eq_span hx
  have hSpan : (IsLocalRing.maximalIdeal (X.presheaf.stalk (η : X))).comap
      (X.presheaf.stalkSpecializes (specializes_rfl : (η : X) ⤳ (η : X))).hom =
        Ideal.span {StructureSheaf.toStalk (CommRingCat.of R) x p} := by
    simpa only [TopCat.Presheaf.stalkSpecializes_refl,CommRingCat.hom_id,Ideal.comap_id] using hMax
  have hP : X.ord (algebraMap R X.functionField p) η = 1 := by
    have he := TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_one hdim
      (specializes_rfl : (η : X) ⤳ (η : X)) hSpan
    rw [TauCeti.AlgebraicGeometry.StructureSheaf.algebraMap_functionField_toStalk] at he
    exact he
  refine ⟨η,hx,hP,?_⟩
  intro f hf
  let b : X.presheaf.stalk x := StructureSheaf.toStalk (CommRingCat.of R) x f
  have hf₀ : f ≠ 0 := fun h => hf (h.symm ▸ dvd_zero p)
  have hgf : algebraMap R X.functionField f ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R X.functionField)).mpr hf₀
  have hRead : algebraMap (X.presheaf.stalk x) X.functionField b = algebraMap R X.functionField f :=
    TauCeti.AlgebraicGeometry.StructureSheaf.algebraMap_functionField_toStalk
      (R := CommRingCat.of R) x f
  have hb : b ≠ 0 := by
    intro h
    apply hgf
    exact hRead.symm.trans ((congrArg (algebraMap (X.presheaf.stalk x) X.functionField) h).trans
      (map_zero (algebraMap (X.presheaf.stalk x) X.functionField)))
  have hB : b ∉ IsLocalRing.maximalIdeal (X.presheaf.stalk (η : X)) := by
    intro h
    have hm : f ∈ x.asIdeal := (TauCeti.AlgebraicGeometry.StructureSheaf.toStalk_mem_maximalIdeal_iff
      (R := CommRingCat.of R) x f).mp h
    rw [hx] at hm
    exact hf (Ideal.mem_span_singleton.mp hm)
  have hNot : b ∉ (IsLocalRing.maximalIdeal (X.presheaf.stalk (η : X))).comap
      (X.presheaf.stalkSpecializes (specializes_rfl : (η : X) ⤳ (η : X))).hom := by
    simpa only [TopCat.Presheaf.stalkSpecializes_refl,CommRingCat.hom_id,Ideal.comap_id] using hB
  have hOrd := (TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_zero_iff hdim
      (specializes_rfl : (η : X) ⤳ (η : X)) hb).mpr hNot
  change X.ord (algebraMap (X.presheaf.stalk (η : X)) X.functionField
    (StructureSheaf.toStalk (CommRingCat.of R) x f)) η = 0 at hOrd
  exact (congrArg (fun g : X.functionField => X.ord g η) hRead).symm.trans hOrd

end
end EPI.NativeAffinePrimePolynomialValuation
