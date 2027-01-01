import EPIPaperISexticOriginalCobleReesAffinePuncture
import EPIPaperISexticOriginalCoblePlaneRosterInjective
import Mathlib.Tactic.Ring

/-! A single actual base localization at each original ordered Coble mark,
and the two genuine degree-one elements of the original affine Rees algebra. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.OverOriginalPlane
open EPIOneMarkedRees

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleAffineOrderedMark (k : Fin 10) : K × K :=
  (originalCobleOldRosterA K k, originalCobleOldRosterB K k)

private theorem marked_linear_ne {F : Type u} [Field F] (p : F × F) (c : F) :
    markedGenerator p 0 + MvPolynomial.C c * markedGenerator p 1 ≠ 0 := by
  let z : F × F := (p.1+1,p.2)
  let e := MvPolynomial.eval (markCoordinate z)
  have hx : e (markedGenerator p 0) = 1 :=
    (EPI.MarkedCenter.coordinate_eval z p 0).trans (show (p.1+1)-p.1 = 1 by ring)
  have hy : e (markedGenerator p 1) = 0 :=
    (EPI.MarkedCenter.coordinate_eval z p 1).trans (sub_self p.2)
  intro h
  have hh := congrArg e h
  rw [map_add,map_mul,hx,hy,mul_zero,add_zero,map_zero] at hh
  exact one_ne_zero hh

theorem originalCobleAffineCenter_marked_cut_and_indices (i : Fin 10) :
    let P := markedIdeal (originalCobleAffineOrderedMark K i)
    let J := OriginalCobleOldCoordinateCenter K
    ∃ s : Poly₂ K, s ≠ 0 ∧ IsCoprime P (Ideal.span {s}) ∧
      (∀ j : Fin 10, j ≠ i → s ∈ markedIdeal (originalCobleAffineOrderedMark K j)) ∧
      J.map (algebraMap (Poly₂ K) (Localization.Away s)) =
        P.map (algebraMap (Poly₂ K) (Localization.Away s)) ∧
      ∀ c : K, ∃ t₀ t₁ : BiranII.actualReesIndex J,
        t₀.val = s * (markedGenerator (originalCobleAffineOrderedMark K i) 0 +
          MvPolynomial.C c * markedGenerator (originalCobleAffineOrderedMark K i) 1) ∧
        t₁.val = s * markedGenerator (originalCobleAffineOrderedMark K i) 1 := by
  let p := originalCobleAffineOrderedMark K
  let J := OriginalCobleOldCoordinateCenter K
  let P := markedIdeal (p i)
  have hp : Function.Injective p := originalCobleFinTenPlaneCoordinate_pair_injective K
  obtain ⟨s,hs,hkeep,hcut⟩ := EPI.MarkedCenter.separate p hp i
  have hs_mul (z : Poly₂ K) (hz : z ∈ P) : s*z ∈ J := by
    apply Ideal.mem_iInf.mpr
    intro j
    by_cases hj : j = i
    · subst j
      exact Ideal.mul_mem_left _ s hz
    · rw [mul_comm s z]
      exact Ideal.mul_mem_left (markedIdeal (p j)) z (hcut j hj)
  let L := Localization.Away s
  let e : Poly₂ K →+* L := algebraMap _ _
  have hJ : J.map e = P.map e := by
    apply le_antisymm (Ideal.map_mono (iInf_le (fun j => markedIdeal (p j)) i))
    apply (Ideal.map_le_iff_le_comap).mpr
    intro z hz
    change e z ∈ J.map e
    have hw : e s * e z ∈ J.map e := by
      rw [← map_mul]
      exact Ideal.mem_map_of_mem e (hs_mul z hz)
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := L) s
    have h := Ideal.mul_mem_left (J.map e) (↑(u⁻¹) : L) hw
    rwa [← hu, ← mul_assoc, Units.inv_mul, one_mul] at h
  refine ⟨s,hs,hkeep,hcut,hJ,?_⟩
  intro c
  let U := markedGenerator (p i) 0
  let V := markedGenerator (p i) 1
  have hU : U ∈ P := markedGenerator_mem (p i) 0
  have hV : V ∈ P := markedGenerator_mem (p i) 1
  have hℓ : U+MvPolynomial.C c*V ∈ P :=
    add_mem hU (Ideal.mul_mem_left _ _ hV)
  have hV₀ : V ≠ 0 := (EPIOneMarkedRees.Overlap.Fractions.markedGenerator_prime (p i) 1).ne_zero
  exact ⟨⟨s*(U+MvPolynomial.C c*V),hs_mul _ hℓ,mul_ne_zero hs (marked_linear_ne (p i) c)⟩,
    ⟨s*V,hs_mul _ hV,mul_ne_zero hs hV₀⟩,rfl,rfl⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
