import EPIActualMarkedHasseLattice
import EPI.MarkedPush
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Paper I Lemma 3.1: same ten ordered marks as the actual Hasse lattice,
now in the original affine marked-center ideal over the single k[[t]].
This does not supply the geometric normal blocks of Proposition 2.1. -/
namespace EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIOneMarkedRees MvPolynomial EPIPaperI.OriginalMarkedHasseLattice
open scoped BigOperators

noncomputable section
variable {k : Type*} [Field k]

abbrev Base (k : Type*) := PowerSeries k
abbrev Plane (k : Type*) [Field k] := MvPolynomial (Fin 2) (Base k)
abbrev Marks (k : Type*) := Fin 10 → Base k × Base k
abbrev parameter (k : Type*) [Field k] : Base k := PowerSeries.X
abbrev residue (k : Type*) [Field k] : Base k →+* k := PowerSeries.constantCoeff
abbrev centralMarks (p : Marks k) : Fin 10 → k × k := mapArcMarks (residue k) p

def axis (p : Marks k) (i : Fin 10) (a : Fin 2) : Plane k :=
  (X a : Plane k) - C (markCoordinate (p i) a)

def mark (p : Marks k) (i : Fin 10) : Ideal (Plane k) :=
  Ideal.span (Set.range (axis p i))

def center (p : Marks k) : Ideal (Plane k) := ⨅ i, mark p i

theorem axis_mem_mark (p : Marks k) (i : Fin 10) (a : Fin 2) :
    axis p i a ∈ mark p i := Ideal.subset_span ⟨a, rfl⟩

def differenceAxis (p : Marks k) (i j : Fin 10) : Fin 2 := by
  classical
  exact if residue k (p i).1 = residue k (p j).1 then 1 else 0

private theorem differenceAxis_ne (p : Marks k) (hp : Function.Injective (centralMarks p))
    {i j : Fin 10} (hij : i ≠ j) :
    residue k (markCoordinate (p i) (differenceAxis p i j)) ≠
      residue k (markCoordinate (p j) (differenceAxis p i j)) := by
  classical
  by_cases h : residue k (p i).1 = residue k (p j).1
  · rw [differenceAxis, ite_eq_left h]
    change residue k (p i).2 ≠ residue k (p j).2
    intro h'
    exact hij (hp (Prod.ext h h'))
  · rw [differenceAxis, ite_eq_right h]
    exact h

/-- Distinct reductions imply the true two marked ideals over k[[t]]
are comaximal, not merely disjoint after passage to a field. -/
theorem marked_pairwise_coprime (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    Pairwise (fun i j => IsCoprime (mark p i) (mark p j)) := by
  intro i j hij
  let a := differenceAxis p i j
  let J := mark p i ⊔ mark p j
  have hi : axis p i a ∈ J := (show mark p i ≤ J from le_sup_left) (axis_mem_mark p i a)
  have hj : axis p j a ∈ J := (show mark p j ≤ J from le_sup_right) (axis_mem_mark p j a)
  have he : axis p j a - axis p i a =
      (C (markCoordinate (p i) a - markCoordinate (p j) a) : Plane k) := by
    rw [axis, axis, map_sub]
    abel
  have hmem : (C (markCoordinate (p i) a - markCoordinate (p j) a) : Plane k) ∈ J :=
    he ▸ J.sub_mem hj hi
  have hv : IsUnit (markCoordinate (p i) a - markCoordinate (p j) a) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    rw [map_sub]
    exact sub_ne_zero.mpr (differenceAxis_ne p hp hij)
  exact Ideal.isCoprime_iff_sup_eq.mpr (J.eq_top_of_isUnit_mem hmem (hv.map C))

theorem center_product (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    center p = ∏ i : Fin 10, mark p i := by
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp [center]
  · intro i _ j _ hij
    exact marked_pairwise_coprime p hp hij

private theorem mark_map {F : Type*} [Field F] (f : Base k →+* F) (p : Marks k) (i : Fin 10) :
    (mark p i).map (MvPolynomial.map f) = markedIdeal (mapArcMarks f p i) := by
  rw [mark, markedIdeal, Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext a
  change MvPolynomial.map f (axis p i a) = markedGenerator (mapArcMarks f p i) a
  simp only [axis, markedGenerator, map_sub, MvPolynomial.map_X, MvPolynomial.map_C]
  apply congrArg (fun z : F => (X a : MvPolynomial (Fin 2) F) - C z)
  refine Fin.cases ?_ (fun j => ?_) a
  · rfl
  · rfl

/-- The exact original Alpha centre in either fibre, with the same roster
map as arcHasseMatrix_map. No asserted arbitrary distribution of map over iInf. -/
theorem center_map_same_roster {F : Type*} [Field F] (f : Base k →+* F) (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (hq : Function.Injective (mapArcMarks f p)) :
    (center p).map (MvPolynomial.map f) = EPI.MarkedCenter.center (mapArcMarks f p) := by
  rw [center_product p hp, EPI.MarkedCenter.center_prod (mapArcMarks f p) hq]
  change (Ideal.mapHom (MvPolynomial.map f)) (∏ i : Fin 10, mark p i) = _
  rw [map_prod]
  exact Finset.prod_congr rfl (fun i _ => mark_map f p i)

theorem center_specializes (p : Marks k) (hp : Function.Injective (centralMarks p)) :
    (center p).map (MvPolynomial.map (residue k)) = EPI.MarkedCenter.center (centralMarks p) :=
  center_map_same_roster (residue k) p hp hp

/-- This is a true denominator on the mark-i neighbourhood, not the
parameter t and not a replacement of the marked ideal. -/
def separator (p : Marks k) (i : Fin 10) : Plane k :=
  ∏ j ∈ Finset.univ.erase i, axis p j (differenceAxis p i j)

theorem separator_mem_other_mark (p : Marks k) {i j : Fin 10} (hij : j ≠ i) :
    separator p i ∈ mark p j := by
  apply Ideal.mem_of_dvd _
    (Finset.dvd_prod_of_mem (fun l => axis p l (differenceAxis p i l))
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩))
  exact axis_mem_mark p j (differenceAxis p i j)

theorem separator_residue_at_mark_ne (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) : residue k (MvPolynomial.eval (markCoordinate (p i)) (separator p i)) ≠ 0 := by
  rw [separator, map_prod, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [axis, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, map_sub]
  exact sub_ne_zero.mpr (differenceAxis_ne p hp (Finset.mem_erase.mp hj).1.symm)

theorem denominator_mem_center (p : Marks k) (i : Fin 10) (a : Fin 2) :
    separator p i * axis p i a ∈ center p := by
  apply Ideal.mem_iInf.mpr
  intro j
  by_cases hj : j = i
  · subst j
    exact Ideal.mul_mem_left _ _ (axis_mem_mark p i a)
  · exact Ideal.mul_mem_right _ _ (separator_mem_other_mark p hj)

/-- Inverting that very denominator for the other marks leaves the actual
mark-i ideal; the central t is not inverted. -/
theorem center_map_on_separator {S : Type*} [CommRing S] (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10)
    (f : Plane k →+* S) (hs : IsUnit (f (separator p i))) :
    (center p).map f = (mark p i).map f := by
  rw [center_product p hp]
  change (Ideal.mapHom f) (∏ j : Fin 10, mark p j) = _
  rw [map_prod]
  refine Finset.prod_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => ?_)
  have he : (mark p j).map f = ⊤ :=
    ((mark p j).map f).eq_top_of_isUnit_mem
      (Ideal.mem_map_of_mem f (separator_mem_other_mark p hj)) hs
  exact he.trans Ideal.one_eq_top.symm

end
end EPIPaperI.CriticalActualRelativeTenMarkCenter
