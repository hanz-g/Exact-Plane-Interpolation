import EPINativeCartierRationalSectionBasis
import EPINativeCartierWeilNormalComparison
import EPINativePolynomialOrderMultiplicity
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The descended signed boundary divisor has no affine denominator
in any of its actual Cartier global sections. This is a consequence
of the genuine native prime orders on the same original polynomial
chart, not of rescaling the section basis or assuming effectivity of
the signed divisor. The resulting polynomial basis has exactly the
native H⁰ dimension. -/
namespace EPI.NativeBoundaryCartierPolynomialSections
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry SchemeWeilDivisor
open Scheme.CartierDivisor
open EPI.NativeCartierRationalSectionBasis EPI.NativePolynomialOrderMultiplicity
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  [X.Over (Spec (CommRingCat.of k))] [Nonempty (⊤ : X.Opens)]
attribute [local instance] IsNormalScheme.of_uniqueFactorizationMonoid_stalk
local instance (y : CodimensionOnePoint X) : IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
  IsNormalScheme.isDiscreteValuationRing_stalk _ y.property
local notation "P" => MvPolynomial (Fin 2) k
local notation "K" => FractionRing P

/-- No denominator is possible in the literal global sections of the
actual signed boundary Cartier divisor. The supplied prime data are
the located original off-centre prime orders; each such divisor
coefficient is zero. The coordinate is NOT rescaled. -/
theorem actual_native_boundary_cartier_section_polynomial
    (D : SchemeWeilDivisor X) (e : X.functionField ≃ₐ[k] K)
    (hPrime : ∀ p : P, Irreducible p → ∃ z : CodimensionOnePoint X,
      X.ord (e.symm (algebraMap P K p)) z = 1 ∧
      (∀ a : P, ¬ p ∣ a → X.ord (e.symm (algebraMap P K a)) z = 0) ∧
      WeilDivisor.coeff D z = 0) :
    let C := equivCartierDivisorOfUniqueFactorizationMonoid D
    ∀ t : Γ(C.sheaf,⊤), ∃ a : P,
      algebraMap P K a = e (nativeCartierRationalRead k C t) := by
  classical
  intro C t
  let f := nativeCartierRationalRead k C t
  by_cases hf0 : f = 0
  · refine ⟨0,?_⟩
    change algebraMap P K 0 = e f
    simp only [hf0,map_zero]
  let s := Scheme.Modules.Hom.app C.sheafι ⊤ t
  have hs : s ∈ SchemeWeilDivisor.sections D ⊤ := by
    have h := C.sheafι_app_mem ⊤ t
    have hC : C.toWeilDivisor = D :=
      toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid D
    rw [C.actual_sections_eq_toWeilDivisor_normal ⊤,hC] at h
    exact h
  have hRead : f = Scheme.rationalFunctionsEquiv (⊤ : X.Opens) s :=
    actual_native_cartier_rational_read_apply k C t
  have hOrd (z : CodimensionOnePoint X) :
      -WeilDivisor.coeff D z ≤ X.ord f z := by
    have h := (SchemeWeilDivisor.mem_sections_iff.mp hs).resolve_left
      (fun h0 => hf0 (hRead.trans h0)) z trivial
    rw [← hRead] at h
    exact h
  let n : P := IsFractionRing.num P (e f)
  let d : (nonZeroDivisors P) := IsFractionRing.den P (e f)
  have hd0 : (d : P) ≠ 0 := nonZeroDivisors.coe_ne_zero d
  have hRel : IsRelPrime n (d : P) := IsFractionRing.num_den_reduced P (e f)
  have hUnit : IsUnit (d : P) := by
    by_contra hNot
    obtain ⟨p,hp,hpd⟩ := WfDvdMonoid.exists_irreducible_factor hNot hd0
    obtain ⟨z,hz,hOther,hCoeff⟩ := hPrime p hp
    have hpn : ¬ p ∣ n := fun hpn => hp.not_isUnit (hRel hpn hpd)
    let F : P →+* X.functionField := e.symm.toRingHom.comp (algebraMap P K)
    have hF : Function.Injective F := e.symm.injective.comp (IsFractionRing.injective P K)
    have hdNZ : F (d : P) ≠ 0 := (map_ne_zero_iff F hF).mpr hd0
    have hMulK : e f * algebraMap P K (d : P) = algebraMap P K n :=
      (IsFractionRing.num_mul_den_eq_num_iff_eq (A := P) (x := e f) (y := e f)).mpr rfl
    have hMul : f * F (d : P) = F n := by
      apply e.injective
      change e (f * e.symm (algebraMap P K (d : P))) =
        e (e.symm (algebraMap P K n))
      rw [map_mul,e.apply_symm_apply,e.apply_symm_apply]
      exact hMulK
    have hdOrd : 0 < X.ord (F (d : P)) z := by
      rw [actual_native_polynomial_prime_order_multiplicity F hF z p hp hz hOther
        (d : P) hd0]
      exact_mod_cast multiplicity_pos_of_dvd hpd (hp.prime.finiteMultiplicity_iff_ne_zero.mpr hd0)
    have hnOrd : X.ord (F n) z = 0 := hOther n hpn
    have hfOrd := hOrd z
    rw [hCoeff,neg_zero] at hfOrd
    have hEq := congrArg (fun a : X.functionField => X.ord a z) hMul
    rw [X.ord_mul hf0 hdNZ,hnOrd] at hEq
    omega
  exact IsFractionRing.isInteger_of_isUnit_den (A := P) (x := e f) hUnit

/-- A finite basis of actual sections of the SAME Cartier boundary
divisor reads into linearly independent, unrescaled original
polynomials. Its roster is literally Fin h⁰. -/
theorem actual_native_boundary_cartier_polynomial_basis
    [IsProper (X ↘ Spec (CommRingCat.of k))]
    (D : SchemeWeilDivisor X) (e : X.functionField ≃ₐ[k] K)
    (hPrime : ∀ p : P, Irreducible p → ∃ z : CodimensionOnePoint X,
      X.ord (e.symm (algebraMap P K p)) z = 1 ∧
      (∀ a : P, ¬ p ∣ a → X.ord (e.symm (algebraMap P K a)) z = 0) ∧
      WeilDivisor.coeff D z = 0) :
    let C := equivCartierDivisorOfUniqueFactorizationMonoid D
    let m := Module.finrank k Γ(C.sheaf,⊤)
    ∃ (b : Module.Basis (Fin m) k Γ(C.sheaf,⊤)) (c : Fin m → P),
      LinearIndependent k c ∧
      (∀ i, algebraMap P K (c i) = e (nativeCartierRationalRead k C (b i))) ∧
      Submodule.span Γ(X,⊤) (Set.range (fun i => Scheme.Modules.Hom.app C.sheafι ⊤ (b i))) =
        C.sections ⊤ := by
  classical
  intro C m
  obtain ⟨b,hInd,hSpan⟩ := actual_native_cartier_rational_section_basis k C
  have h (i : Fin m) : ∃ a : P,
      algebraMap P K a = e (nativeCartierRationalRead k C (b i)) :=
    actual_native_boundary_cartier_section_polynomial k D e hPrime (b i)
  choose c hc using h
  let L := (IsScalarTower.toAlgHom k P K).toLinearMap
  have hI : LinearIndependent k (fun i : Fin m => e (nativeCartierRationalRead k C (b i))) :=
    hInd.map' e.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have hEq : L ∘ c = fun i : Fin m => e (nativeCartierRationalRead k C (b i)) :=
    funext hc
  exact ⟨b,c,LinearIndependent.of_comp L (hEq.symm ▸ hI),hc,hSpan⟩

end
end EPI.NativeBoundaryCartierPolynomialSections
