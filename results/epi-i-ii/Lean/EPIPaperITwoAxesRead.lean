import TauCeti.RingTheory.Node.BranchSequence
import EPIPaperITwoGeometric

/-! The restrictions of the split equation xy=0 to its two axes, in our projective coordinates. -/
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

open TauCeti.NodeAlgebra TauCeti

abbrev XY (K : Type u) [Field K] := NodeAlgebra K 0

abbrev toPoly (K : Type u) [Field K] : Aff K ≃ₐ[K] Polynomial K :=
  uniqueAlgEquiv K (Fin 1)

theorem constant (p : Aff K) :
    (toPoly K p).coeff 0 = eval (0 : Fin 1 → K) p := by
  have h : Polynomial.constantCoeff.comp (toPoly K).toRingHom = eval (0 : Fin 1 → K) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change (uniqueAlgEquiv K (Fin 1) (C c)).coeff 0 = eval (0 : Fin 1 → K) (C c)
      simp [uniqueAlgEquiv_apply]
    intro i
    change (uniqueAlgEquiv K (Fin 1) (MvPolynomial.X i)).coeff 0 =
      eval (0 : Fin 1 → K) (MvPolynomial.X i)
    simp [uniqueAlgEquiv_apply]
  exact DFunLike.congr_fun h p

def restriction (K : Type u) [Field K] : XY K →+* Aff K × Aff K :=
  let g := (toPoly K).symm.toRingEquiv
  (g.prodCongr g).toRingHom.comp (branchMap K).toRingHom

theorem restriction_injective (K : Type u) [Field K] : Function.Injective (restriction K) :=
  let g := (toPoly K).symm.toRingEquiv
  (g.prodCongr g).injective.comp (branchMap_injective K)

theorem equal_value (x : XY K) :
    eval (0 : Fin 1 → K) (restriction K x).1 = nodeValue K x ∧
    eval (0 : Fin 1 → K) (restriction K x).2 = nodeValue K x := by
  rw [← constant, ← constant]
  change (toPoly K ((toPoly K).symm ((branchMap K x).1))).coeff 0 = _ ∧
    (toPoly K ((toPoly K).symm ((branchMap K x).2))).coeff 0 = _
  rw [(toPoly K).apply_symm_apply,(toPoly K).apply_symm_apply]
  exact ⟨coeff_zero_branchMap_fst K x,coeff_zero_branchMap_snd K x⟩

end
end EPI.Incidence.Coble.TwoBranches
