import BiranIIUniversalEtaleTaylorRing
import Mathlib.RingTheory.RingHom.Etale

/-! Actual universal Taylor morphism on the original étale coordinate
ring A. The map takes each original coordinate X_i to its actual value
in A plus the corresponding truncated epsilon. Existence and uniqueness
are the genuine formal étale lifts of the identity of A through the
nilpotent augmentation, not a choice of coefficients at one mark. -/
namespace BiranII.UniversalEtaleTaylor
open MvPolynomial UniversalEtaleTaylorRing
set_option autoImplicit false
noncomputable section
universe u
variable {k A : Type u} [CommRing k] [CommRing A]

def shiftedCoordinateMap (φ : MvPolynomial (Fin 2) k →+* A) (n : ℕ) :
    MvPolynomial (Fin 2) k →+* Truncated A n :=
  MvPolynomial.eval₂Hom
    ((Ideal.Quotient.mk _).comp (MvPolynomial.C.comp (φ.comp MvPolynomial.C)))
    (fun i => Ideal.Quotient.mk _ (MvPolynomial.C (φ (MvPolynomial.X i)) +
      MvPolynomial.X i))

theorem augmentation_shiftedCoordinateMap
    (φ : MvPolynomial (Fin 2) k →+* A) (n : ℕ) (hn : n ≠ 0) :
    (augmentation A n hn).comp (shiftedCoordinateMap φ n) = φ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,shiftedCoordinateMap,MvPolynomial.eval₂Hom_C]
    change augmentation A n hn (Ideal.Quotient.mk _ (MvPolynomial.C (φ (MvPolynomial.C a)))) = _
    rw [augmentation_mk]
    simp
  · intro i
    rw [RingHom.comp_apply,shiftedCoordinateMap,MvPolynomial.eval₂Hom_X']
    rw [augmentation_mk]
    simp

theorem existsUnique_universalEtaleTaylor
    (φ : MvPolynomial (Fin 2) k →+* A) (hφ : φ.Etale)
    (n : ℕ) (hn : n ≠ 0) :
    ∃! T : A →+* Truncated A n,
      (augmentation A n hn).comp T = RingHom.id A ∧
      T.comp φ = shiftedCoordinateMap φ n := by
  let P := MvPolynomial (Fin 2) k
  let _ : Algebra P A := φ.toAlgebra
  let _ : Algebra P (Truncated A n) := (shiftedCoordinateMap φ n).toAlgebra
  let _ : Algebra.Etale P A := hφ
  let q : Truncated A n →ₐ[P] A :=
    { toRingHom := augmentation A n hn
      commutes' := RingHom.congr_fun (augmentation_shiftedCoordinateMap φ n hn) }
  have hq : Function.Surjective q := augmentation_surjective A n hn
  have hnil : IsNilpotent (RingHom.ker q.toRingHom) :=
    ⟨n,augmentation_ker_pow A n hn⟩
  let T : A →ₐ[P] Truncated A n :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id P A) q hq hnil
  have hT : q.comp T = AlgHom.id P A :=
    Algebra.FormallySmooth.comp_liftOfSurjective (AlgHom.id P A) q hq hnil
  refine ⟨T.toRingHom,⟨?_,RingHom.ext (fun x => T.commutes x)⟩,?_⟩
  · exact RingHom.ext (fun x => AlgHom.congr_fun hT x)
  · intro S hS
    let S' : A →ₐ[P] Truncated A n :=
      { toRingHom := S
        commutes' := RingHom.congr_fun hS.2 }
    have hST : S' = T := by
      apply Algebra.FormallyUnramified.lift_unique' q hnil
      apply AlgHom.ext
      intro a
      exact (RingHom.congr_fun hS.1 a).trans (AlgHom.congr_fun hT a).symm
    exact congrArg AlgHom.toRingHom hST

def universalEtaleTaylor
    (φ : MvPolynomial (Fin 2) k →+* A) (hφ : φ.Etale)
    (n : ℕ) (hn : n ≠ 0) : A →+* Truncated A n :=
  (existsUnique_universalEtaleTaylor φ hφ n hn).exists.choose

theorem universalEtaleTaylor_spec
    (φ : MvPolynomial (Fin 2) k →+* A) (hφ : φ.Etale)
    (n : ℕ) (hn : n ≠ 0) :
    (augmentation A n hn).comp (universalEtaleTaylor φ hφ n hn) = RingHom.id A ∧
    (universalEtaleTaylor φ hφ n hn).comp φ = shiftedCoordinateMap φ n :=
  (existsUnique_universalEtaleTaylor φ hφ n hn).exists.choose_spec
end
end BiranII.UniversalEtaleTaylor
