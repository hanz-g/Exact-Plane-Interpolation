import EPIPaperICobleSecondNativeExceptionalQuotient
import EPIPaperICobleSecondBlowupNativeChartQuotient

/-! Reducing one actual native chart of a two-generator second Rees
blow-up by its actual exceptional ideal gives an affine line over the
same centre quotient. Both the coefficient arrow and the chart variable
are read back. No comparison between different base affines is assumed. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open BiranII
open scoped Polynomial
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t : actualReesIndex I)

theorem nativeExceptionalChart_polynomial_of_presentation
    (a b : A) (ht : t.val = a) (hb : b ∈ I)
    (e : (A[X] ⧸ seamRelationIdeal a b) ≃+* actualReesChart I t)
    (he : ∀ x : A, e (Ideal.Quotient.mk _ (Polynomial.C x)) =
      algebraMap A (actualReesChart I t) x) :
    ∃ E : nativeExceptionalChartRing I t ≃+* (A ⧸ I)[X],
      (∀ c : A ⧸ I, E (nativeExceptionalChartBase I t c) = Polynomial.C c) ∧
      E (nativeExceptionalChartQuotient I t (e (Ideal.Quotient.mk _ (Polynomial.X : A[X])))) =
        Polynomial.X := by
  let B := actualReesChart I t
  let D := A ⧸ I
  let C := nativeExceptionalChartRing I t
  let J := seamRelationIdeal a b
  let qa : A →+* D := Ideal.Quotient.mk I
  let q : A[X] →+* (A[X] ⧸ J) := Ideal.Quotient.mk J
  let qb : B →+* C := nativeExceptionalChartQuotient I t
  let c : D →+* C := nativeExceptionalChartBase I t
  let p : A[X] →+* D[X] := Polynomial.mapRingHom qa
  let f : A[X] →+* C := qb.comp (e.toRingHom.comp q)
  have haz : qa a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (ht ▸ t.property.1)
  have hbz : qa b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
  have hJ : J ≤ RingHom.ker p := by
    change Ideal.span (Set.singleton (Polynomial.C a * Polynomial.X - Polynomial.C b)) ≤
      RingHom.ker p
    apply Ideal.span_le.mpr
    intro z hz
    have hz' := Set.mem_singleton_iff.mp hz
    subst z
    change Polynomial.map qa (Polynomial.C a * Polynomial.X - Polynomial.C b) = (0 : D[X])
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      haz, hbz, map_zero, zero_mul, sub_zero]
  let l : (A[X] ⧸ J) →+* D[X] := Ideal.Quotient.lift J p fun z hz => hJ hz
  let r : B →+* D[X] := l.comp e.symm.toRingHom
  have hLift (z : A[X]) : r (e (q z)) = p z := by
    change l (e.symm (e (q z))) = p z
    exact (congrArg l (e.symm_apply_apply (q z))).trans (Ideal.Quotient.lift_mk _ _ _)
  have hRigid : r (algebraMap A B t.val) = 0 := by
    have hh : qa t.val = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr t.property.1
    calc
      _ = r (e (q (Polynomial.C t.val))) := (congrArg r (he t.val)).symm
      _ = p (Polynomial.C t.val) := hLift _
      _ = Polynomial.C (qa t.val) := Polynomial.map_C _
      _ = 0 := (congrArg (fun x : D => Polynomial.C x) hh).trans (map_zero _)
  have hN : nativeExceptionalIdeal I t ≤ RingHom.ker r := by
    change Ideal.span (Set.singleton (algebraMap A B t.val)) ≤ RingHom.ker r
    apply Ideal.span_le.mpr
    intro z hz
    exact (Set.mem_singleton_iff.mp hz).symm ▸ hRigid
  let g : C →+* D[X] := Ideal.Quotient.lift (nativeExceptionalIdeal I t) r fun z hz => hN hz
  have hg (z : A[X]) : g (f z) = p z := by
    change g (qb (e (q z))) = p z
    exact (Ideal.Quotient.lift_mk _ _ _).trans (hLift z)
  have hc (x : A) : c (qa x) = f (Polynomial.C x) := by
    have hq : c (qa x) = qb (algebraMap A B x) := Ideal.quotientMap_mk
    exact hq.trans (congrArg qb (he x)).symm
  let k : D[X] →+* C := Polynomial.eval₂RingHom c (f Polynomial.X)
  have hk : k.comp p = f := by
    apply Polynomial.ringHom_ext
    · intro x
      change k (p (Polynomial.C x)) = f (Polynomial.C x)
      calc
        _ = k (Polynomial.C (qa x)) := congrArg k (Polynomial.map_C _)
        _ = c (qa x) := Polynomial.eval₂_C _ _
        _ = _ := hc x
    · change k (p (Polynomial.X : A[X])) = f Polynomial.X
      exact (congrArg k (Polynomial.map_X qa)).trans (Polynomial.eval₂_X _ _)
  have hfs : Function.Surjective f :=
    (Ideal.Quotient.mk_surjective (I := nativeExceptionalIdeal I t)).comp
      (e.surjective.comp (Ideal.Quotient.mk_surjective (I := J)))
  have hps : Function.Surjective p :=
    Polynomial.map_surjective qa (Ideal.Quotient.mk_surjective (I := I))
  have hgi : Function.Injective g := by
    intro x y h
    obtain ⟨x', rfl⟩ := hfs x
    obtain ⟨y', rfl⟩ := hfs y
    have hh : p x' = p y' := (hg x').symm.trans (h.trans (hg y'))
    have hx : k (p x') = f x' := RingHom.congr_fun hk x'
    have hy : k (p y') = f y' := RingHom.congr_fun hk y'
    exact hx.symm.trans ((congrArg k hh).trans hy)
  have hgs : Function.Surjective g := by
    intro z
    obtain ⟨q', hq'⟩ := hps z
    exact ⟨f q', (hg q').trans hq'⟩
  let E : C ≃+* D[X] := RingEquiv.ofBijective g ⟨hgi,hgs⟩
  refine ⟨E, ?_, ?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) z
    change g (c (qa x)) = Polynomial.C (qa x)
    exact (congrArg g (hc x)).trans ((hg _).trans (Polynomial.map_C _))
  · change g (f Polynomial.X) = Polynomial.X
    exact (hg _).trans (Polynomial.map_X qa)

end EPIPaperI.CobleSecondBlowupChart
