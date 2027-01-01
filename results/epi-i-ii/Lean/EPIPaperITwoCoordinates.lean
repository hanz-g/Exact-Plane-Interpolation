import EPIPaperITwoAffineStalk

/-! Transport closed points of the affine line to zero, allowing arbitrary residue field identifications. -/
namespace EPI.Incidence.Coble.TwoBranches
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
open MvPolynomial
variable {R : Type u} [CommRing R]

theorem at_value [IsAlgClosed K] {M : Ideal (Aff K)} (h : M.IsMaximal) :
    ∃ a : Fin 1 → K, M = RingHom.ker (eval a) := by
  obtain ⟨a,e⟩ := eq_vanishingIdeal_singleton_of_isMaximal K h
  refine ⟨a,?_⟩
  ext p
  rw [e,mem_vanishingIdeal_singleton_iff,aeval_eq_eval,RingHom.mem_ker]

def translate (a : Fin 1 → K) : Aff K ≃ₐ[K] Aff K :=
  AlgEquiv.ofAlgHom
    (aeval fun i => MvPolynomial.X i + C (a i))
    (aeval fun i => MvPolynomial.X i - C (a i))
    (by ext i; simp)
    (by ext i; simp)

def coordinate (a : Fin 1 → K) (σ : K ≃+* K) : Aff K ≃+* Aff K :=
  (translate a).toRingEquiv.trans (mapEquiv (Fin 1) σ)

theorem coordinate_at_zero (a : Fin 1 → K) (σ : K ≃+* K) (p : Aff K) :
    eval (0 : Fin 1 → K) (coordinate a σ p) = σ (eval a p) := by
  have h : (eval (0 : Fin 1 → K)).comp (coordinate a σ).toRingHom =
      σ.toRingHom.comp (eval a) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change eval _ (MvPolynomial.map σ.toRingHom (translate a (C c))) = σ (eval a (C c))
      simp [translate]
    · intro i
      change eval _ (MvPolynomial.map σ.toRingHom (translate a (MvPolynomial.X i))) =
        σ (eval a (MvPolynomial.X i))
      simp [translate]
  exact DFunLike.congr_fun h p

end
end EPI.Incidence.Coble.TwoBranches
