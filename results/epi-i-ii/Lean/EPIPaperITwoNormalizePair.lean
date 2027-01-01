import EPIPaperITwoDenominator

/-! The fibre product is the localization of the ordinary split node at the origin. -/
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

theorem common_denominator (z : Node K) :
    ∃ p q : XY K, nodeValue K q = 1 ∧ z * includeXY K q = includeXY K p := by
  obtain ⟨a,b,hb,e⟩ := denominator z.val.1
  obtain ⟨c,d,hd,g⟩ := denominator z.val.2
  have same : eval (0 : Fin 1 → K) a = eval (0 : Fin 1 → K) c := by
    rw [← residue0_map,← residue0_map]
    change residue0 K (germ K a) = residue0 K (germ K c)
    rw [← e,← g,map_mul,map_mul,germ,residue0_map,residue0_map,hb,hd,mul_one,mul_one]
    exact z.property
  obtain ⟨p,hp⟩ := polynomial_glue a c same
  obtain ⟨q,hq⟩ := polynomial_glue b d (hb.trans hd.symm)
  refine ⟨p,q,?_,?_⟩
  · rw [← (equal_value q).1,hq]
    exact hb
  · apply Subtype.ext
    change (z.val.1 * germ K (restriction K q).1,z.val.2 * germ K (restriction K q).2) =
      (germ K (restriction K p).1,germ K (restriction K p).2)
    rw [hq,hp]
    exact Prod.ext e g

def node_local (K : Type u) [Field K] :
    Node K ≃+* Localization.AtPrime (closedIdeal K) := by
  letI := (includeXY K).toAlgebra
  haveI : IsLocalization (closedIdeal K).primeCompl (Node K) := by
    apply (isLocalization_iff _ _).mpr
    refine ⟨fun y => unit_witness _ y.2,?_,?_⟩
    · intro z
      obtain ⟨p,q,hq,h⟩ := common_denominator z
      have v : nodeValue K q ≠ 0 := hq.trans_ne one_ne_zero
      exact ⟨⟨p,⟨q,v⟩⟩,h⟩
    · intro x y h
      exact ⟨1,congrArg (fun t => ((1 : (closedIdeal K).primeCompl) : XY K) * t)
        (include_inj K h)⟩
  exact (IsLocalization.algEquiv (closedIdeal K).primeCompl _ _).toRingEquiv

end
end EPI.Incidence.Coble.TwoBranches
