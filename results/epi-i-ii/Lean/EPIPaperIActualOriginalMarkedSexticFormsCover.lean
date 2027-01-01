import EPI.ImageSmooth
import EPI.IncidenceChecks
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! Same original marked sextic. Its three degree-six forms cover the
whole actual binary Proj, by passing a homogeneous prime to the fraction
field of its quotient and using the already verified original marked
basepoint-free theorem on that very field. No arithmetic certificate
is recomputed and no closed-point-only criterion is used. -/
namespace EPI.Incidence.Coble.FirstNormalNativeLine
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open EPI.Incidence.Marked hiding X
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
private abbrev B (K : Type u) [Field K] := MvPolynomial (Fin 2) K
private abbrev G (K : Type u) [Field K] := homogeneousSubmodule (Fin 2) K
variable (K : Type u) [Field K]
variable (e : FieldOfDefinition →+* K)

private theorem markedForm_map_to_pair {L : Type u} [Field L]
    (f : B K →+* L) (i : Fin 3) :
    f (EPI.Incidence.Image.V (point e) i) =
      EPI.Incidence.Image.atPair (point ((f.comp MvPolynomial.C).comp e))
        (fun j : Fin 2 => f (MvPolynomial.X j)) i := by
  fin_cases i <;>
    simp [EPI.Incidence.Image.V, EPI.Incidence.Image.atPair,
      EPI.Incidence.Marked.triple, EPI.Incidence.Marked.binaryX,
      EPI.Incidence.Marked.binaryY, EPI.Incidence.Marked.binaryZ,
      EPI.Incidence.Marked.point, Function.comp_apply]
  simp only [map_ofNat]

variable [CharZero K]

/-- The actual three forms, in their original labelled order, are
homogeneous of degree six and cover polynomial Proj over the original
coefficient embedding e. -/
theorem actual_original_marked_sextic_forms_cover :
    (∀ i : Fin 3, EPI.Incidence.Image.V (point e) i ∈ G K 6) ∧
    (⨆ i : Fin 3, Proj.basicOpen (G K) (EPI.Incidence.Image.V (point e) i)) = ⊤ := by
  refine ⟨fun i => EPI.Incidence.Image.V_degree (point e) i, ?_⟩
  classical
  apply top_unique
  intro p _
  apply Opens.mem_iSup.mpr
  by_contra! h
  simp only [Proj.mem_basicOpen, Decidable.not_not] at h
  let I : Ideal (B K) := p.asHomogeneousIdeal.toIdeal
  let : I.IsPrime := p.isPrime
  let R := B K ⧸ I
  let L := FractionRing R
  let g : R →+* L := algebraMap R L
  let q : B K →+* L := g.comp (Ideal.Quotient.mk I)
  let c : K →+* L := q.comp MvPolynomial.C
  let : CharZero L := charZero_of_injective_ringHom c.injective
  let e' : FieldOfDefinition →+* L := c.comp e
  have hq (z : B K) : q z = 0 ↔ z ∈ I := by
    constructor
    · intro hz
      have hh : g ((Ideal.Quotient.mk I) z) = g 0 :=
        hz.trans (map_zero g).symm
      exact Ideal.Quotient.eq_zero_iff_mem.mp ((IsFractionRing.injective R L) hh)
    · intro hz
      change g ((Ideal.Quotient.mk I) z) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]
  let a : Fin 2 → L := fun i => q (MvPolynomial.X i)
  have ha : a ≠ 0 := by
    intro hz
    apply p.not_irrelevant_le
    change (HomogeneousIdeal.irrelevant (G K)).toIdeal ≤ I
    rw [MvPolynomial.irrelevant_eq_span_X, Ideal.span_le, Set.range_subset_iff]
    intro i
    exact (hq _).mp (congrFun hz i)
  have hn : EPI.Incidence.Image.atPair (point e') a ≠ 0 :=
    EPI.Incidence.Image.atPair_ne (opens e') (point_solves e') ha
  apply hn
  funext i
  exact (markedForm_map_to_pair K e q i).symm.trans ((hq _).mpr (h i))

end
end EPI.Incidence.Coble.FirstNormalNativeLine
