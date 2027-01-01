import EPIPaperITwoGerm

/-! Use denominator one at the origin to synchronize unrelated fractions on the two axes. -/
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

theorem unit_witness (x : XY K) (h : nodeValue K x ≠ 0) : IsUnit (includeXY K x) := by
  have l : eval (0 : Fin 1 → K) (restriction K x).1 ≠ 0 := (equal_value x).1.trans_ne h
  have r : eval (0 : Fin 1 → K) (restriction K x).2 ≠ 0 := (equal_value x).2.trans_ne h
  refine node_unit _ ((residue0_map _).trans_ne l) ?_ ?_
  · exact IsLocalization.map_units (Disk K) (⟨(restriction K x).1,l⟩ : (origin K).primeCompl)
  · exact IsLocalization.map_units (Disk K) (⟨(restriction K x).2,r⟩ : (origin K).primeCompl)

theorem denominator (x : Disk K) : ∃ p q : Aff K,
    eval (0 : Fin 1 → K) q = 1 ∧ x * germ K q = germ K p := by
  obtain ⟨⟨p,⟨q,hq⟩⟩,e⟩ := IsLocalization.surj (origin K).primeCompl x
  let a := (eval (0 : Fin 1 → K) q)⁻¹
  refine ⟨p * C a,q * C a,?_,?_⟩
  · rw [map_mul,eval_C]
    exact mul_inv_cancel₀ (show eval (0 : Fin 1 → K) q ≠ 0 from hq)
  · change x * germ K q = germ K p at e
    rw [map_mul,← mul_assoc,e,map_mul]

end
end EPI.Incidence.Coble.TwoBranches
