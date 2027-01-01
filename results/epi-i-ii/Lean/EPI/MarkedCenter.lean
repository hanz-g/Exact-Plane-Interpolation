import EPI.JetCRT
import EPI.ChartExtension
import EPIOneMarkedReesZeroDescent

/-! Arbitrarily many fixed ordered affine points. The blowup center is
the ideal of their union. One selected denominator can test a specified
weight without moving any point. -/
namespace EPI.MarkedCenter
open EPIOneMarkedRees EPIOneMarkedRees.Overlap.Fractions
open EPI.PolynomialJet MvPolynomial BiranII
noncomputable section
set_option autoImplicit false
variable {K ι : Type*} [Field K]

theorem coordinate_eval (p q : K × K) (i : Fin 2) :
    eval (markCoordinate p) (markedGenerator q i) = markCoordinate p i - markCoordinate q i := by
  rw [markedGenerator,map_sub,eval_X,eval_C]

theorem eval_zero (p : K × K) {f : R K} (hf : f ∈ markedIdeal p) :
    eval (markCoordinate p) f = 0 := by
  have h : markedIdeal p ≤ RingHom.ker (eval (markCoordinate p)) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact (coordinate_eval p p i).trans (sub_self _)
  exact h hf

theorem cross_axes (p q : K × K) :
    ¬ markedGenerator p 0 ∣ markedGenerator q 1 := by
  let z : K × K := (p.1,q.2 + 1)
  intro h
  have hh := map_dvd (eval (markCoordinate z)) h
  rw [coordinate_eval,coordinate_eval] at hh
  change p.1-p.1 ∣ q.2+1-q.2 at hh
  simp at hh

theorem cancel_power {A : Type*} [CommRing A] {P : Ideal A} {s f : A}
    (h : IsCoprime P (Ideal.span {s})) {m r : ℕ}
    (hf : s ^ r * f ∈ P ^ m) : f ∈ P ^ m := by
  have e : IsCoprime (P ^ m) (Ideal.span {s^r}) := by
    rw [← Ideal.span_singleton_pow]
    exact h.pow
  obtain ⟨u,hu,v,hv,he⟩ := Ideal.isCoprime_iff_exists.mp e
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hv
  have e' : f = u*f + a*(s^r*f) := by
    calc
      f = 1 * f := (one_mul _).symm
      _ = _ := by rw [← he];ring
  rw [e']
  exact add_mem (Ideal.mul_mem_right _ _ hu) (Ideal.mul_mem_left _ _ hf)

variable (p : ι → K × K)
abbrev center : Ideal (R K) := ⨅ i, markedIdeal (p i)

variable [Fintype ι]

def axis (l : Fin 2) : R K := ∏ i, markedGenerator (p i) l

theorem axis_ne (l : Fin 2) : axis p l ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => (markedGenerator_prime (p i) l).ne_zero

theorem axis_mem (l : Fin 2) : axis p l ∈ center p :=
  Ideal.mem_iInf.mpr fun i => Ideal.mem_of_dvd _
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (markedGenerator_mem _ _)

theorem axes_pair : hasChartPair (center p) := by
  refine ⟨axis p 0,axis_mem p 0,axis p 1,axis_mem p 1,axis_ne p 0,axis_ne p 1,?_⟩
  have h (s : Finset ι) (a : R K) :
      (∏ i ∈ s, markedGenerator (p i) 0) ∣ a * axis p 1 →
      (∏ i ∈ s, markedGenerator (p i) 0) ∣ a := by
    classical
    induction s using Finset.induction_on generalizing a with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      intro e
      have hx := markedGenerator_prime (p i) 0
      have hn : ¬ markedGenerator (p i) 0 ∣ axis p 1 := by
        intro bad
        obtain ⟨j,_,hb⟩ := (hx.dvd_finsetProd_iff _).mp bad
        exact cross_axes _ _ hb
      obtain ⟨b,rfl⟩ := (hx.dvd_or_dvd (dvd_of_mul_right_dvd e)).resolve_right hn
      rw [mul_assoc,mul_dvd_mul_iff_left hx.ne_zero] at e
      exact mul_dvd_mul_left _ (ih b e)
  exact h Finset.univ

theorem center_bijective :
    Function.Bijective (algebraMap (R K) (reesProjGamma (center p))) :=
  ChartExtension.global_bijective _ (axes_pair p)

theorem separate (hp : Function.Injective p) (i : ι) :
    ∃ s : R K, s ≠ 0 ∧ IsCoprime (markedIdeal (p i)) (Ideal.span {s}) ∧
      ∀ j, j ≠ i → s ∈ markedIdeal (p j) := by
  classical
  have h : IsCoprime (markedIdeal (p i))
      (⨅ j ∈ Finset.univ.erase i, markedIdeal (p j)) :=
    Ideal.isCoprime_biInf fun j hj =>
      marked_coprime (hp.ne (Finset.mem_erase.mp hj).1.symm)
  obtain ⟨a,ha,s,hs,e⟩ := Ideal.isCoprime_iff_exists.mp h
  refine ⟨s,?_,Ideal.isCoprime_iff_exists.mpr
    ⟨a,ha,s,Ideal.subset_span (Set.mem_singleton s),e⟩,?_⟩
  · intro h0
    rw [h0,add_zero] at e
    have ex := eval_zero _ ha
    rw [e,map_one] at ex
    exact one_ne_zero ex
  · intro j hj
    exact Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hs j) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)

theorem test_chart (hp : Function.Injective p) (i : ι) :
    ∃ t : actualReesIndex (center p), ∀ (m : ℕ) (f : R K),
      algebraMap (R K) (actualReesChart (center p) t) f ∈
        (markedIdeal (p i) ^ m).map (algebraMap _ (actualReesChart (center p) t)) ↔
        f ∈ markedIdeal (p i) ^ m := by
  obtain ⟨s,hs,hc,hm⟩ := separate p hp i
  let a := markedGenerator (p i) 0
  have ht : a*s ∈ center p := by
    apply Ideal.mem_iInf.mpr
    intro j
    by_cases h : j = i
    · rw [h]
      exact Ideal.mul_mem_right _ _ (markedGenerator_mem _ _)
    · exact Ideal.mul_mem_left _ _ (hm j h)
  let t : actualReesIndex (center p) :=
    ⟨a*s,ht,mul_ne_zero (markedGenerator_prime _ _).ne_zero hs⟩
  refine ⟨t,fun m f => ⟨fun hh => ?_,Ideal.mem_map_of_mem _⟩⟩
  obtain ⟨r,hr⟩ := ChartExtension.contract_chart (center p) t _ f hh
  have hsub : center p ≤ markedIdeal (p i) := iInf_le _ i
  have hl : (a*s)^r * f ∈ markedIdeal (p i) ^ r * markedIdeal (p i)^m :=
    Ideal.mul_mono (Ideal.pow_right_mono hsub r) le_rfl hr
  rw [mul_pow,mul_assoc,← pow_add] at hl
  exact cancel_power hc (centered_cancel_pow (p i) 0 m r _ hl)

end
end EPI.MarkedCenter
