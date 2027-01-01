import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! An actual absolute factor of a generic plane polynomial is defined
over a finite Galois coefficient field in characteristic zero. We
descend the literal factor and its literal quotient together, rather
than assume a splitting field. Every coefficient conjugate of this
factor remains absolutely irreducible. -/
namespace EPI.NativeGenericMovingMember
open MvPolynomial
set_option autoImplicit false
noncomputable section
universe u
variable {F E : Type u} [Field F] [Field E] {n : ℕ}

/-- Field extension reflects units of the actual polynomial ring:
nonconstant terms cannot disappear under an injective coefficient map. -/
theorem field_polynomial_map_reflects_unit (f : F →+* E)
    (p : MvPolynomial (Fin n) F) (hp : IsUnit (MvPolynomial.map f p)) :
    IsUnit p := by
  obtain ⟨a,ha,he⟩ := isUnit_iff_eq_C_of_isReduced.mp hp
  have hc : f (constantCoeff p) = a := by
    have h := congrArg (fun z : MvPolynomial (Fin n) E => constantCoeff z) he
    rw [constantCoeff_map,constantCoeff_C] at h
    exact h
  have hpC : p = C (constantCoeff p) :=
    MvPolynomial.map_injective f f.injective (by rw [he,map_C,hc])
  have hconst : IsUnit (constantCoeff p) :=
    isUnit_iff_ne_zero.mpr (fun hz => ha.ne_zero (hc.symm.trans (by rw [hz,map_zero])))
  exact hpC.symm ▸ hconst.map C

/-- Irreducibility after field extension implies irreducibility before
extension, with the same literal polynomial. -/
theorem field_polynomial_map_reflects_irreducible (f : F →+* E)
    (p : MvPolynomial (Fin n) F) (hp : Irreducible (MvPolynomial.map f p)) :
    Irreducible p := by
  refine ⟨fun h => hp.not_isUnit (h.map (MvPolynomial.map f)),?_⟩
  intro a b he
  have hh : MvPolynomial.map f p = MvPolynomial.map f a * MvPolynomial.map f b := by
    rw [he,map_mul]
  rcases hp.isUnit_or_isUnit hh with h | h
  · exact Or.inl (field_polynomial_map_reflects_unit f a h)
  · exact Or.inr (field_polynomial_map_reflects_unit f b h)

/-- An irreducible actual generic polynomial has an absolutely
irreducible factor over a finite Galois coefficient field. The
divisibility is over that very finite field, not just its closure. -/
theorem actual_finite_galois_absolute_factor [CharZero F]
    (p : MvPolynomial (Fin n) F) (hp : Irreducible p) :
    ∃ L : FiniteGaloisIntermediateField F (AlgebraicClosure F),
      ∃ u₀ : MvPolynomial (Fin n) L,
        Irreducible (MvPolynomial.map (algebraMap L (AlgebraicClosure F)) u₀) ∧
        Irreducible u₀ ∧
        u₀ ∣ MvPolynomial.map (algebraMap F L) p := by
  classical
  let C₀ := AlgebraicClosure F
  let pC := MvPolynomial.map (algebraMap F C₀) p
  have hPunit : ¬ IsUnit pC := fun h =>
    hp.not_isUnit (field_polynomial_map_reflects_unit (algebraMap F C₀) p h)
  have hP0 : pC ≠ 0 := by
    intro h
    exact hp.ne_zero (MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective F C₀)
      (h.trans (map_zero (MvPolynomial.map (algebraMap F C₀))).symm))
  obtain ⟨u,hu,v,hprod⟩ := WfDvdMonoid.exists_irreducible_factor hPunit hP0
  let s : Set C₀ := (↑(u.coeffs ∪ v.coeffs) : Set C₀)
  let _ : Finite s := Set.finite_coe_iff.mpr ((u.coeffs ∪ v.coeffs).finite_toSet)
  let L := FiniteGaloisIntermediateField.adjoin F s
  let e : L →+* C₀ := algebraMap L C₀
  have hLift (w : MvPolynomial (Fin n) C₀) (hw : (w.coeffs : Set C₀) ⊆ s) :
      ∃ w₀ : MvPolynomial (Fin n) L, MvPolynomial.map e w₀ = w := by
    apply (mem_range_map_iff_coeffs_subset (f := e)).mpr
    intro a ha
    exact ⟨⟨a,FiniteGaloisIntermediateField.subset_adjoin F s (hw ha)⟩,rfl⟩
  obtain ⟨u₀,hU⟩ := hLift u (fun a ha => Finset.mem_union_left _ ha)
  obtain ⟨v₀,hV⟩ := hLift v (fun a ha => Finset.mem_union_right _ ha)
  have hEq : MvPolynomial.map (algebraMap F L) p = u₀*v₀ := by
    apply MvPolynomial.map_injective e e.injective
    rw [MvPolynomial.map_map,map_mul,hU,hV,
      show e.comp (algebraMap F L) = algebraMap F C₀ from
        (IsScalarTower.algebraMap_eq F L C₀).symm]
    exact hprod
  have hAbs : Irreducible (MvPolynomial.map e u₀) := hU.symm ▸ hu
  exact ⟨L,u₀,hAbs,field_polynomial_map_reflects_irreducible e u₀ hAbs,⟨v₀,hEq⟩⟩

variable {C₀ : Type u} [Field C₀] [Algebra F E] [Algebra F C₀] [Algebra E C₀]
  [IsScalarTower F E C₀] [Normal F C₀]

/-- Normal lifting of the actual coefficient automorphism preserves
absolute irreducibility of the actual chosen polynomial. -/
theorem actual_absolute_irreducible_conjugate
    (w : MvPolynomial (Fin n) E)
    (hw : Irreducible (MvPolynomial.map (algebraMap E C₀) w))
    (g : E ≃ₐ[F] E) :
    Irreducible (MvPolynomial.map (algebraMap E C₀)
      (MvPolynomial.map g.toAlgHom.toRingHom w)) := by
  let h := g.liftNormal C₀
  have he : MvPolynomial.map (algebraMap E C₀) (MvPolynomial.map g.toAlgHom.toRingHom w) =
      MvPolynomial.map h.toAlgHom.toRingHom (MvPolynomial.map (algebraMap E C₀) w) := by
    apply MvPolynomial.ext
    intro d
    simp only [coeff_map]
    exact (g.liftNormal_commutes C₀ (w.coeff d)).symm
  rw [he]
  exact (MulEquiv.irreducible_iff (MvPolynomial.mapEquiv (Fin n) h.toRingEquiv)).mpr hw
end
end EPI.NativeGenericMovingMember
