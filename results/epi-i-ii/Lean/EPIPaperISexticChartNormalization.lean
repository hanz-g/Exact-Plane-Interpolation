/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring

/-! Narrow namespaced exact upstream support from Tau Ceti 36c3a6a1a733119b5df3dc6028e26d69ecca6a8c, MvPolynomial/HomogeneousLocalization and MvPolynomial/Homogeneous/Basic. No geometric rank or marked assumptions. -/
noncomputable section
open HomogeneousLocalization

namespace EPIPaperISexticChartNorm

open _root_.MvPolynomial

attribute [local instance] _root_.MvPolynomial.gradedAlgebra

variable {R σ : Type*} [CommRing R]

/-- The normalized coordinate `Xⱼ / Xᵢ` on the standard projective chart `D₊(Xᵢ)`. -/
noncomputable def awayXRatio (i j : σ) :
    Away (homogeneousSubmodule σ R) (X i) :=
  Away.mk _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R i)) 1 (X j)
    ((mem_homogeneousSubmodule _ _).mpr (by simpa using isHomogeneous_X R j))

/-- The normalized coordinate is the homogeneous fraction with numerator `Xⱼ`
and denominator `Xᵢ`. -/
theorem awayXRatio_def (i j : σ) :
    awayXRatio (R := R) i j =
      Away.mk _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R i)) 1 (X j)
        ((mem_homogeneousSubmodule _ _).mpr (by simpa using isHomogeneous_X R j)) := by rfl


/-- The denominator coordinate is one on its standard chart. -/
@[simp]
theorem awayXRatio_self (i : σ) : awayXRatio (R := R) i i = 1 :=
  by
    rw [awayXRatio_def]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_one]
    -- Compare fractions in the full localization; the degree-zero inclusion is injective.
    change Localization.mk (X i)
      (⟨(X i) ^ 1, by use 1⟩ : Submonoid.powers (X i : MvPolynomial σ R)) = 1
    simp only [pow_one, Localization.mk_self_mk]

/-- The normalized coordinate maps to `Xᵢ⁻¹ Xⱼ` in the full localization. -/
theorem val_awayXRatio (i j : σ) :
    algebraMap (Away (homogeneousSubmodule σ R) (X i))
        (Localization.Away (X i : MvPolynomial σ R)) (awayXRatio i j) =
      IsLocalization.Away.invSelf (X i : MvPolynomial σ R) *
        algebraMap (MvPolynomial σ R) (Localization.Away (X i : MvPolynomial σ R)) (X j) := by
  rw [awayXRatio_def, HomogeneousLocalization.algebraMap_apply]
  -- The inclusion sends a homogeneous fraction to the same fraction in the full localization.
  change Localization.mk (X j)
    (⟨(X i) ^ 1, by use 1⟩ : Submonoid.powers (X i : MvPolynomial σ R)) = _
  simp [IsLocalization.Away.invSelf, ← Localization.mk_eq_mk',
    ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]

/-- Scaling all variables by `a` scales the value of a degree-`n` homogeneous polynomial
by `a ^ n`, after any change of coefficient ring.

This is not a global `simp` lemma: the degree `n` cannot be inferred from its left-hand side. -/
theorem eval₂_const_mul {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n)
    (f : R →+* S) (g : σ → S) (a : S) :
    _root_.MvPolynomial.eval₂ f (fun i ↦ a * g i) p =
      a ^ n * _root_.MvPolynomial.eval₂ f g p := by
  classical
  simp only [_root_.MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : ∑ i ∈ d.support, d i = n := (hp.degree_eq_sum_deg_support hd).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- A homogeneous polynomial evaluated at normalized coordinates is its
homogeneous fraction with the corresponding power of `Xᵢ` as denominator. -/
theorem aeval_awayXRatio {n : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous n) (i : σ) :
    MvPolynomial.aeval (awayXRatio (R := R) i) p =
      Away.mk _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R i)) n p (by simpa using
        hp) := by
  apply HomogeneousLocalization.val_injective
  let L := Localization.Away (X i : MvPolynomial σ R)
  let φ : MvPolynomial σ R →+* L := algebraMap _ _
  let c : L := IsLocalization.Away.invSelf (X i : MvPolynomial σ R)
  have hcomp :
      (algebraMap (Away (homogeneousSubmodule σ R) (X i)) L).comp
          (MvPolynomial.aeval (awayXRatio (R := R) i)).toRingHom =
        MvPolynomial.eval₂Hom (φ.comp (C : R →+* MvPolynomial σ R)) (fun j ↦ c * φ (X j)) := by
    apply ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_C, eval₂Hom_C]
      rw [HomogeneousLocalization.algebraMap_apply]
      exact (HomogeneousLocalization.val_algebraMap (homogeneousSubmodule σ R)
        (Submonoid.powers (X i)) r).trans
          (IsScalarTower.algebraMap_apply R (MvPolynomial σ R) L r)
    · intro j
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_X, eval₂Hom_X'] using val_awayXRatio (R := R) i j
  have heval : MvPolynomial.eval₂Hom (φ.comp (C : R →+* MvPolynomial σ R))
      (fun j : σ ↦ φ (X j)) = φ := by
    apply ringHom_ext <;> simp
  -- Express evaluation as composition before applying the polynomial homomorphism identity.
  change ((algebraMap (Away (homogeneousSubmodule σ R) (X i)) L).comp
    (MvPolynomial.aeval (awayXRatio (R := R) i)).toRingHom) p = _
  rw [hcomp]
  -- The homogeneous scaling law is stated for eval₂ rather than its bundled homomorphism.
  change MvPolynomial.eval₂ (φ.comp C) (fun j ↦ c * φ (X j)) p = _
  rw [eval₂_const_mul hp]
  -- Bundle the remaining evaluation so that the homomorphism identity heval applies.
  change c ^ n * MvPolynomial.eval₂Hom (φ.comp C) (fun j ↦ φ (X j)) p = _
  rw [heval]
  dsimp only [c, φ, L]
  rw [IsLocalization.Away.invSelf, ← Localization.mk_eq_mk',
    ← Localization.mk_one_eq_algebraMap, Localization.mk_pow, Localization.mk_mul]
  simp only [one_pow, one_mul]
  -- Both denominators have the same value; only their subtype membership proofs differ.
  change Localization.mk p _ = Localization.mk p _
  congr 1
  exact Subtype.ext (by simp)

/-- Normalized coordinates generate the standard chart over the coefficient ring. -/
theorem adjoin_range_awayXRatio (i : σ) :
    Algebra.adjoin R (Set.range (awayXRatio (R := R) i)) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ ((mem_homogeneousSubmodule _ _).mpr
    (isHomogeneous_X R i)) z
  have hpn : p.IsHomogeneous n := by simpa using hp
  rw [← EPIPaperISexticChartNorm.aeval_awayXRatio hpn i]
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨p, rfl⟩

variable {R B σ : Type*} [CommRing R] [CommRing B]

/-- When `Xᵢ` maps to one, evaluation at normalized coordinates followed
by the degree-zero localization map recovers the original polynomial homomorphism. -/
theorem lift_comp_aeval_awayXRatio (φ : MvPolynomial σ R →+* B) (i : σ)
    (h : φ (X i) = 1) :
    (Away.lift (homogeneousSubmodule σ R) φ (h ▸ isUnit_one)).comp
      (aeval (awayXRatio (R := R) i)).toRingHom = φ := by
  have hu : (h ▸ isUnit_one : IsUnit (φ (X i))).unit = 1 :=
    Units.ext (((h ▸ isUnit_one : IsUnit (φ (X i))).unit_spec).trans h)
  apply ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    -- The localization scalar law uses degree-zero coefficients, before scalar-tower transport.
    change Away.lift _ φ _ (algebraMap (homogeneousSubmodule σ R 0)
      (Away (homogeneousSubmodule σ R) (X i))
      (algebraMap R (homogeneousSubmodule σ R 0) r)) = _
    rw [Away.lift_algebraMap]
    rfl
  · intro j
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_X, awayXRatio_def]
    rw [Away.lift_mk]
    simp only [hu, one_pow, inv_one, Units.val_one, mul_one]

end EPIPaperISexticChartNorm
