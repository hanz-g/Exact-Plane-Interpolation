import EPIPaperISexticOriginalPlaneLocalCenteredParameters
import EPIPaperISexticOriginalPlaneLocalPowerJets
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-! The literal centered polynomial quotients and the actual ambient plane
stalk quotients at the same original §13.6 mark, in every order, with the
canonical quotient transition maps. This file does not construct a completion. -/

noncomputable section
namespace EPIPaperISexticProj

universe u
variable (K : Type u) [Field K]

private def planeTranslate (v : Fin 2 → K) : AffPlane K →ₐ[K] AffPlane K :=
  MvPolynomial.aeval (fun j : Fin 2 => MvPolynomial.X j + MvPolynomial.C (v j))

private theorem planeTranslate_X (v : Fin 2 → K) (j : Fin 2) :
    planeTranslate K v (MvPolynomial.X j) = MvPolynomial.X j + MvPolynomial.C (v j) :=
  MvPolynomial.aeval_X _ _

private theorem planeTranslate_C (v : Fin 2 → K) (c : K) :
    planeTranslate K v (MvPolynomial.C c) = MvPolynomial.C c := by
  change planeTranslate K v (algebraMap K (AffPlane K) c) = algebraMap K (AffPlane K) c
  exact (planeTranslate K v).commutes c

private theorem planeTranslate_cancel (v : Fin 2 → K) :
    (planeTranslate K v).comp (planeTranslate K (fun j => -v j)) =
      AlgHom.id K (AffPlane K) := by
  apply MvPolynomial.algHom_ext
  intro j
  change planeTranslate K v (planeTranslate K (fun i => -v i) (MvPolynomial.X j)) =
    MvPolynomial.X j
  rw [planeTranslate_X, map_add, planeTranslate_X, planeTranslate_C, map_neg]
  abel

private theorem planeTranslate_cancel' (v : Fin 2 → K) :
    (planeTranslate K (fun j => -v j)).comp (planeTranslate K v) =
      AlgHom.id K (AffPlane K) := by
  apply MvPolynomial.algHom_ext
  intro j
  change planeTranslate K (fun i => -v i) (planeTranslate K v (MvPolynomial.X j)) =
    MvPolynomial.X j
  rw [planeTranslate_X, map_add, planeTranslate_X, planeTranslate_C, map_neg]
  abel

variable (a : K) (ha : IsUnit a)

/-- The polynomial variable in the model at the origin is sent to the actual
centered affine coordinate, retaining the actual ordered E0 center. -/
def literalOriginalY0CenteredPolynomialEquiv : AffPlane K ≃ₐ[K] AffPlane K :=
  let v := literalOriginalE0CenterCoord K a ha
  AlgEquiv.ofAlgHom (planeTranslate K (fun j => -v j)) (planeTranslate K v)
    (planeTranslate_cancel' K v) (planeTranslate_cancel K v)

theorem literalOriginalY0CenteredPolynomialEquiv_X (j : Fin 2) :
    literalOriginalY0CenteredPolynomialEquiv K a ha (MvPolynomial.X j) =
      MvPolynomial.X j - MvPolynomial.C (literalOriginalE0CenterCoord K a ha j) := by
  let v := literalOriginalE0CenterCoord K a ha
  change planeTranslate K (fun i => -v i) (MvPolynomial.X j) =
    MvPolynomial.X j - MvPolynomial.C (v j)
  rw [planeTranslate_X, map_neg, sub_eq_add_neg]

theorem literalOriginalY0CenteredPolynomialEquiv_C (c : K) :
    literalOriginalY0CenteredPolynomialEquiv K a ha (MvPolynomial.C c) = MvPolynomial.C c := by
  change literalOriginalY0CenteredPolynomialEquiv K a ha (algebraMap K (AffPlane K) c) =
    algebraMap K (AffPlane K) c
  exact (literalOriginalY0CenteredPolynomialEquiv K a ha).commutes c

theorem literalOriginalY0CenteredPolynomialEquiv_map_origin :
    (MvPolynomial.idealOfVars (Fin 2) K).map
      (literalOriginalY0CenteredPolynomialEquiv K a ha).toRingEquiv.toRingHom =
        literalOriginalY0PlanePointIdeal K a ha := by
  let e := (literalOriginalY0CenteredPolynomialEquiv K a ha).toRingEquiv.toRingHom
  let z : Fin 2 → AffPlane K := fun j => MvPolynomial.X j -
    MvPolynomial.C (literalOriginalE0CenterCoord K a ha j)
  have hX (j : Fin 2) : e (MvPolynomial.X j) = z j :=
    literalOriginalY0CenteredPolynomialEquiv_X K a ha j
  have himage : e '' (Set.range (MvPolynomial.X : Fin 2 → AffPlane K)) = Set.range z := by
    ext f
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hf⟩
      exact ⟨j, (hX j).symm.trans hf⟩
    · rintro ⟨j, hf⟩
      exact ⟨MvPolynomial.X j, ⟨j, rfl⟩, (hX j).trans hf⟩
  change (Ideal.span (Set.range (MvPolynomial.X : Fin 2 → AffPlane K))).map e =
    literalOriginalY0PlanePointIdeal K a ha
  rw [Ideal.map_span, himage]
  exact (literalOriginalY0PlanePointIdeal_eq_centeredSpan K a ha).symm

private theorem centeredMapPow (n : ℕ) :
    (literalOriginalY0PlanePointIdeal K a ha)^n =
      ((MvPolynomial.idealOfVars (Fin 2) K)^n).map
        (literalOriginalY0CenteredPolynomialEquiv K a ha).toRingEquiv.toRingHom := by
  rw [Ideal.map_pow, literalOriginalY0CenteredPolynomialEquiv_map_origin]

/-- Polynomial truncation at the origin is canonically identified with the
same marked ambient plane localization modulo its actual maximal-ideal power. -/
def literalOriginalY0CenteredAmbientJetEquiv (n : ℕ) :
    (AffPlane K ⧸ (MvPolynomial.idealOfVars (Fin 2) K)^n) ≃+*
      (LiteralOriginalY0PlaneLocal K a ha ⧸
        (IsLocalRing.maximalIdeal (LiteralOriginalY0PlaneLocal K a ha))^n) :=
  (Ideal.quotientEquiv ((MvPolynomial.idealOfVars (Fin 2) K)^n)
    ((literalOriginalY0PlanePointIdeal K a ha)^n)
    (literalOriginalY0CenteredPolynomialEquiv K a ha).toRingEquiv
    (centeredMapPow K a ha n)).trans (literalOriginalY0PlaneLocalPowEquiv K a ha n).toRingEquiv

theorem literalOriginalY0CenteredAmbientJetEquiv_mk (n : ℕ) (f : AffPlane K) :
    literalOriginalY0CenteredAmbientJetEquiv K a ha n
      (Ideal.Quotient.mk ((MvPolynomial.idealOfVars (Fin 2) K)^n) f) =
    Ideal.Quotient.mk ((IsLocalRing.maximalIdeal (LiteralOriginalY0PlaneLocal K a ha))^n)
      (algebraMap (AffPlane K) (LiteralOriginalY0PlaneLocal K a ha)
        (literalOriginalY0CenteredPolynomialEquiv K a ha f)) := by
  change literalOriginalY0PlaneLocalPowEquiv K a ha n
      (Ideal.Quotient.mk ((literalOriginalY0PlanePointIdeal K a ha)^n)
        (literalOriginalY0CenteredPolynomialEquiv K a ha f)) = _
  exact literalOriginalY0PlaneLocalPowEquiv_mk K a ha n _

/-- Naturality for every truncation, including order zero. -/
theorem literalOriginalY0CenteredAmbientJetEquiv_factor {m n : ℕ} (h : m ≤ n)
    (q : AffPlane K ⧸ (MvPolynomial.idealOfVars (Fin 2) K)^n) :
    Ideal.Quotient.factorPow (IsLocalRing.maximalIdeal (LiteralOriginalY0PlaneLocal K a ha))
      h (literalOriginalY0CenteredAmbientJetEquiv K a ha n q) =
    literalOriginalY0CenteredAmbientJetEquiv K a ha m
      (Ideal.Quotient.factorPow (MvPolynomial.idealOfVars (Fin 2) K) h q) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [literalOriginalY0CenteredAmbientJetEquiv_mk, Ideal.Quotient.factor_mk,
    Ideal.Quotient.factor_mk, literalOriginalY0CenteredAmbientJetEquiv_mk]

end EPIPaperISexticProj
