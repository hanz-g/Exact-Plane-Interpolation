import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! Paper I §13.6. The base-point-free sextic linear series on Proj. This module supplies the cover. The global morphism is separate. -/
noncomputable section
open AlgebraicGeometry MvPolynomial TopologicalSpace
open HomogeneousLocalization

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Poly (S : Type*) [CommRing S] := MvPolynomial (Fin 2) S
abbrev grade (S : Type*) [CommRing S] := MvPolynomial.homogeneousSubmodule (Fin 2) S

def coordX (S : Type*) [CommRing S] : Poly S := MvPolynomial.X 0
def coordZ (S : Type*) [CommRing S] : Poly S := MvPolynomial.X 1
def formA (S : Type*) [CommRing S] : Poly S := (coordX S)^2 * (coordZ S)^4
def formB (S : Type*) [CommRing S] : Poly S := (coordX S)^6 + coordX S * (coordZ S)^5
def formC (S : Type*) [CommRing S] : Poly S :=
  MvPolynomial.C (89 : S) * ((coordX S)^5 * coordZ S) + (coordZ S)^6

theorem x_seventh (S : Type*) [CommRing S] :
    (coordX S)^7 = coordX S * formB S - coordZ S * formA S := by
  unfold formA formB
  ring

theorem z_ninth (S : Type*) [CommRing S] :
    (coordZ S)^9 = (coordZ S)^3 * formC S -
      (MvPolynomial.C (89 : S) * (coordX S)^3) * formA S := by
  unfold formA formC
  ring

theorem formA_grade (S : Type*) [CommRing S] : formA S ∈ grade S 6 :=
  (MvPolynomial.isHomogeneous_X_pow (R := S) (0 : Fin 2) 2).mul
    (MvPolynomial.isHomogeneous_X_pow (R := S) (1 : Fin 2) 4)

theorem formB_grade (S : Type*) [CommRing S] : formB S ∈ grade S 6 :=
  (MvPolynomial.isHomogeneous_X_pow (R := S) (0 : Fin 2) 6).add
    ((MvPolynomial.isHomogeneous_X S (0 : Fin 2)).mul
      (MvPolynomial.isHomogeneous_X_pow (R := S) (1 : Fin 2) 5))

theorem formC_grade (S : Type*) [CommRing S] : formC S ∈ grade S 6 :=
  (((MvPolynomial.isHomogeneous_X_pow (R := S) (0 : Fin 2) 5).mul
      (MvPolynomial.isHomogeneous_X S (1 : Fin 2))).C_mul (89 : S)).add
    (MvPolynomial.isHomogeneous_X_pow (R := S) (1 : Fin 2) 6)

def forms (S : Type*) [CommRing S] (i : Fin 3) : Poly S :=
  if i = 0 then formA S else if i = 1 then formB S else formC S

@[simp] theorem forms_0 (S : Type*) [CommRing S] : forms S 0 = formA S := rfl
@[simp] theorem forms_1 (S : Type*) [CommRing S] : forms S 1 = formB S := rfl
@[simp] theorem forms_2 (S : Type*) [CommRing S] : forms S 2 = formC S := rfl

theorem forms_grade (S : Type*) [CommRing S] (i : Fin 3) : forms S i ∈ grade S 6 := by
  unfold forms
  split_ifs
  · exact formA_grade S
  · exact formB_grade S
  · exact formC_grade S

theorem powers_mem_of_forms_mem {S : Type*} [CommRing S] (J : Ideal (Poly S))
    (ha : formA S ∈ J) (hb : formB S ∈ J) (hc : formC S ∈ J) :
    (coordX S)^7 ∈ J ∧ (coordZ S)^9 ∈ J := by
  constructor
  · rw [x_seventh]
    exact J.sub_mem (J.mul_mem_left _ hb) (J.mul_mem_left _ ha)
  · rw [z_ninth]
    exact J.sub_mem (J.mul_mem_left _ hc) (J.mul_mem_left _ ha)

/-- Proof adapted without new mathematical content from Tau Ceti 36c3a6a1a733119b5df3dc6028e26d69ecca6a8c,
    TauCeti/RingTheory/MvPolynomial/HomogeneousLocalization.lean, lines 167–183.
    The local helper avoids importing the vendor polynomial closure for this first root. -/
private theorem literal_irrelevant_eq_span_X (σ R : Type*) [CommRing R] :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule σ R)).toIdeal =
      Ideal.span (Set.range (X : σ → MvPolynomial σ R)) := by
  have h1 : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) = idealOfVars σ R ^ 1 :=
    (pow_one _).symm
  ext p
  rw [h1, mem_pow_idealOfVars_iff']
  simp only [HomogeneousIdeal.toIdeal_irrelevant, RingHom.mem_ker,
    GradedRing.projZeroRingHom_apply]
  -- Identify the graded decomposition projection with the polynomial homogeneous component.
  rw [show ((DirectSum.decompose (homogeneousSubmodule σ R) p 0 :
      homogeneousSubmodule σ R 0) : MvPolynomial σ R) = homogeneousComponent 0 p from
      decomposition.decompose'_apply p 0, homogeneousComponent_zero, C_eq_zero]
  refine ⟨fun h d hd ↦ ?_, fun h ↦ h 0 (by simp)⟩
  obtain rfl : d = 0 := by
    simpa [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] using hd
  exact h

/-- All of Proj over the fixed base ring, not just its closed geometric points. -/
theorem sextic_basicOpen_cover (S : Type*) [CommRing S] :
    (⨆ i : Fin 3, Proj.basicOpen (grade S) (forms S i)) = ⊤ := by
  classical
  refine top_le_iff.mp fun p _ => TopologicalSpace.Opens.mem_iSup.mpr ?_
  by_contra! H
  simp only [Proj.mem_basicOpen, Decidable.not_not] at H
  let J : Ideal (Poly S) := p.asHomogeneousIdeal.toIdeal
  have hA : formA S ∈ J := forms_0 S ▸ H 0
  have hB : formB S ∈ J := forms_1 S ▸ H 1
  have hC : formC S ∈ J := forms_2 S ▸ H 2
  obtain ⟨hX7, hZ9⟩ := powers_mem_of_forms_mem J hA hB hC
  have hp : J.IsPrime := p.isPrime
  have hX : coordX S ∈ J := hp.mem_of_pow_mem 7 hX7
  have hZ : coordZ S ∈ J := hp.mem_of_pow_mem 9 hZ9
  apply p.not_irrelevant_le
  change (HomogeneousIdeal.irrelevant (grade S)).toIdeal ≤ J
  rw [literal_irrelevant_eq_span_X, Ideal.span_le, Set.range_subset_iff]
  intro j
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) j with rfl | rfl
  · exact hX
  · exact hZ

/-- Literal three affine charts for the sextic sections. They are indexed by
Fin 3 even over a base where one of the sections could be zero. -/
def sexticAffineCover (S : Type*) [CommRing S] :
    (Proj (grade S)).AffineOpenCover where
  I₀ := Fin 3
  X i := ↧(Away (grade S) (forms S i))
  f i := Proj.awayι (grade S) (forms S i) (forms_grade S i) (by decide : 0 < (6 : ℕ))
  idx p := (TopologicalSpace.Opens.mem_iSup.mp
    ((sextic_basicOpen_cover S).ge (Set.mem_univ p))).choose
  covers p := by
    change p ∈ (Proj.awayι (grade S) _ _ _).opensRange
    rw [Proj.opensRange_awayι]
    exact (TopologicalSpace.Opens.mem_iSup.mp
      ((sextic_basicOpen_cover S).ge (Set.mem_univ p))).choose_spec

end EPIPaperISexticProj
