import EPIPaperISexticOriginalCobleDVRFirstGenericMarkedCentre

/-! Literal original separating polynomials, now over the same
fraction field. The selected two shifted coordinates generate the
actual localized generic centre and form the required regular pair. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIOneMarkedRees EPIOneMarkedRees.Overlap.Fractions
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.OriginalMarkedHasseLattice (mapArcMarks)
open scoped nonZeroDivisors
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev L := FractionRing (PowerSeries K)
private abbrev P := MvPolynomial (Fin 2) (L K)
private abbrev f : PowerSeries K →+* L K := algebraMap _ _
private abbrev m := originalCobleDVRGenericAffineCoefficient K
private abbrev p := originalCobleDVRMarkedArc K v
private abbrev q := originalCobleDVRGenericMarks K v
private abbrev J := originalCobleDVRGenericMarkedCenter K v

abbrev originalCobleDVRGenericMarkedSeparator (i : Fin 10) : P K :=
  m K (separator (p K v) i)

private theorem eval_coefficient_map (i : Fin 10) :
    (MvPolynomial.eval (markCoordinate (q K v i))).comp (m K) =
      (f K).comp (MvPolynomial.eval (markCoordinate (p K v i))) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change MvPolynomial.eval (markCoordinate (q K v i))
      (MvPolynomial.map (f K) (MvPolynomial.C a)) =
      f K (MvPolynomial.eval (markCoordinate (p K v i)) (MvPolynomial.C a))
    rw [MvPolynomial.map_C,MvPolynomial.eval_C,MvPolynomial.eval_C]
  · intro j
    change MvPolynomial.eval (markCoordinate (q K v i))
      (MvPolynomial.map (f K) (MvPolynomial.X j)) =
      f K (MvPolynomial.eval (markCoordinate (p K v i)) (MvPolynomial.X j))
    rw [MvPolynomial.map_X,MvPolynomial.eval_X,MvPolynomial.eval_X]
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · rfl

theorem originalCobleDVRGenericMarkedSeparator_eval_ne (i : Fin 10) :
    MvPolynomial.eval (markCoordinate (q K v i)) (originalCobleDVRGenericMarkedSeparator K v i) ≠ 0 := by
  intro h
  have hR : MvPolynomial.eval (markCoordinate (p K v i)) (separator (p K v) i) ≠ 0 := by
    intro h0
    exact separator_residue_at_mark_ne (p K v) (originalCobleDVRMarkedArc_central_injective K v) i
      ((congrArg (residue K) h0).trans (map_zero (residue K)))
  have hE := DFunLike.congr_fun (eval_coefficient_map K v i) (separator (p K v) i)
  exact hR ((IsFractionRing.injective (PowerSeries K) (L K))
    (hE.symm.trans (h.trans (map_zero (f K)).symm)))

theorem originalCobleDVRGenericMarkedSeparator_ne (i : Fin 10) :
    originalCobleDVRGenericMarkedSeparator K v i ≠ 0 := by
  intro h
  exact originalCobleDVRGenericMarkedSeparator_eval_ne K v i
    ((congrArg (MvPolynomial.eval (markCoordinate (q K v i))) h).trans (map_zero _))

private theorem marked_map (i : Fin 10) :
    (mark (p K v) i).map (m K)=markedIdeal (q K v i) := by
  rw [mark,markedIdeal,Ideal.map_span,← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext a
  change MvPolynomial.map (f K) (axis (p K v) i a)=markedGenerator (q K v i) a
  simp only [axis,markedGenerator,map_sub,MvPolynomial.map_X,MvPolynomial.map_C]
  apply congrArg (fun z : L K => (MvPolynomial.X a : P K)-MvPolynomial.C z)
  refine Fin.cases ?_ (fun j => ?_) a
  · rfl
  · rfl

theorem originalCobleDVRGenericMarkedSeparator_other_mark (i j : Fin 10) (h : j≠i) :
    originalCobleDVRGenericMarkedSeparator K v i ∈ markedIdeal (q K v j) :=
  (congrArg (fun I : Ideal (P K) => originalCobleDVRGenericMarkedSeparator K v i∈I)
    (marked_map K v j)).mp
      (Ideal.mem_map_of_mem (m K) (separator_mem_other_mark (p K v) h))

abbrev OriginalCobleDVRGenericMarkedLocalRing (i : Fin 10) :=
  Localization.Away (originalCobleDVRGenericMarkedSeparator K v i)
private abbrev B (i : Fin 10) := OriginalCobleDVRGenericMarkedLocalRing K v i
abbrev originalCobleDVRGenericMarkedLocalCentre (i : Fin 10) : Ideal (B K v i) :=
  (J K v).map (algebraMap (P K) (B K v i))
abbrev originalCobleDVRGenericMarkedLocalAxis (i : Fin 10) (a : Fin 2) : B K v i :=
  algebraMap (P K) (B K v i) (markedGenerator (q K v i) a)

theorem originalCobleDVRGenericMarkedLocalCentre_own (i : Fin 10) :
    originalCobleDVRGenericMarkedLocalCentre K v i =
      (markedIdeal (q K v i)).map (algebraMap (P K) (B K v i)) := by
  let e : P K →+* B K v i := algebraMap _ _
  let φ := e.comp (m K)
  have hu : IsUnit (φ (separator (p K v) i)) :=
    IsLocalization.Away.algebraMap_isUnit (originalCobleDVRGenericMarkedSeparator K v i)
  calc
    _ = ((center (p K v)).map (m K)).map e :=
      congrArg (Ideal.map e) (originalCobleDVRGenericMarkedCenter_eq K v).symm
    _ = (center (p K v)).map φ := Ideal.map_map _ _
    _ = (mark (p K v) i).map φ :=
      center_map_on_separator (p K v) (originalCobleDVRMarkedArc_central_injective K v) i φ hu
    _ = ((mark (p K v) i).map (m K)).map e := (Ideal.map_map _ _).symm
    _ = _ := congrArg (Ideal.map e) (marked_map K v i)

theorem originalCobleDVRGenericMarkedLocalCentre_span (i : Fin 10) :
    Ideal.span (Set.range (originalCobleDVRGenericMarkedLocalAxis K v i)) =
      originalCobleDVRGenericMarkedLocalCentre K v i := by
  rw [originalCobleDVRGenericMarkedLocalCentre_own K v i,markedIdeal,Ideal.map_span,← Set.range_comp]; rfl

theorem originalCobleDVRGenericMarkedLocalAxis_mem (i : Fin 10) (a : Fin 2) :
    originalCobleDVRGenericMarkedLocalAxis K v i a ∈ originalCobleDVRGenericMarkedLocalCentre K v i :=
  (originalCobleDVRGenericMarkedLocalCentre_span K v i) ▸ Ideal.subset_span ⟨a,rfl⟩

theorem originalCobleDVRGenericMarkedLocalCentre_pair (i : Fin 10) :
    Ideal.span ({originalCobleDVRGenericMarkedLocalAxis K v i 0,
      originalCobleDVRGenericMarkedLocalAxis K v i 1} : Set (B K v i)) =
      originalCobleDVRGenericMarkedLocalCentre K v i := by
  have h : Set.range (originalCobleDVRGenericMarkedLocalAxis K v i) =
      ({originalCobleDVRGenericMarkedLocalAxis K v i 0,
        originalCobleDVRGenericMarkedLocalAxis K v i 1} : Set (B K v i)) := by
    ext z
    constructor
    · rintro ⟨b,rfl⟩
      fin_cases b <;> simp
    · intro h
      rcases (show z=originalCobleDVRGenericMarkedLocalAxis K v i 0 ∨
        z=originalCobleDVRGenericMarkedLocalAxis K v i 1 from h) with h | h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩
  exact (congrArg Ideal.span h).symm.trans (originalCobleDVRGenericMarkedLocalCentre_span K v i)

theorem originalCobleDVRGenericMarkedLocalAxis_regular (i : Fin 10) (a : Fin 2) :
    originalCobleDVRGenericMarkedLocalAxis K v i a ∈ (B K v i)⁰ := by
  let d := originalCobleDVRGenericMarkedSeparator K v i
  have hd := originalCobleDVRGenericMarkedSeparator_ne K v i
  let _ : IsDomain (B K v i) := IsLocalization.Away.isDomain (B K v i) hd
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro h
  let e : P K →+* B K v i := algebraMap _ _
  have he : Function.Injective e := IsLocalization.injective (S := B K v i)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  exact (markedGenerator_prime (q K v i) a).ne_zero
    (he (h.trans (map_zero e).symm))

private theorem local_second_axis_regular_mod_first (i : Fin 10) :
    ∀ x : B K v i, originalCobleDVRGenericMarkedLocalAxis K v i 1*x ∈
        Ideal.span (Set.singleton (originalCobleDVRGenericMarkedLocalAxis K v i 0)) →
      x ∈ Ideal.span (Set.singleton (originalCobleDVRGenericMarkedLocalAxis K v i 0)) := by
  let A := P K
  let s := originalCobleDVRGenericMarkedSeparator K v i
  let T := B K v i
  let j : A →+* T := algebraMap _ _
  let z := markedGenerator (q K v i) 0
  let I : Ideal A := Ideal.span (Set.singleton z)
  have hs : s∉markedIdeal (q K v i) :=
    fun h => originalCobleDVRGenericMarkedSeparator_eval_ne K v i (EPI.MarkedCenter.eval_zero _ h)
  have hp := markedGenerator_prime (q K v i) 0
  have hprime : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hle : I≤markedIdeal (q K v i) := Ideal.span_le.mpr (fun x hx =>
    (Set.mem_singleton_iff.mp hx).symm ▸ markedGenerator_mem (q K v i) 0)
  have hdis : Disjoint (Submonoid.powers s : Set A) (I : Set A) := Set.disjoint_left.mpr (by
    intro a ha haI
    obtain ⟨r,hr⟩ := (Submonoid.mem_powers_iff a s).mp ha
    exact hs (hle (hprime.mem_of_pow_mem r (hr.symm ▸ haI))))
  have hu : (I.map j).comap j=I :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s) T hprime hdis
  have hpr : (I.map j).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s) T I hprime hdis
  have hnot : j (markedGenerator (q K v i) 1)∉I.map j := by
    intro h
    change markedGenerator (q K v i) 1∈(I.map j).comap j at h
    have h' : markedGenerator (q K v i) 1∈I :=
      (congrArg (fun Q : Ideal A => markedGenerator (q K v i) 1∈Q) hu).mp h
    exact EPI.MarkedCenter.cross_axes (q K v i) (q K v i) (Ideal.mem_span_singleton.mp h')
  have hmap : I.map j=Ideal.span (Set.singleton (j z)) :=
    (Ideal.map_span j _).trans (congrArg Ideal.span (Set.image_singleton (f := ⇑j) (a := z)))
  change ∀ x : T, j (markedGenerator (q K v i) 1)*x ∈ Ideal.span (Set.singleton (j z)) →
    x∈Ideal.span (Set.singleton (j z))
  intro x hx
  rw [← hmap] at hx ⊢
  exact (hpr.mem_or_mem hx).resolve_left hnot

theorem originalCobleDVRGenericMarkedLocal_second_regular_mod_first (i : Fin 10) :
    Ideal.Quotient.mk (Ideal.span ({originalCobleDVRGenericMarkedLocalAxis K v i 0} : Set (B K v i)))
      (originalCobleDVRGenericMarkedLocalAxis K v i 1) ∈
      ((B K v i) ⧸ Ideal.span ({originalCobleDVRGenericMarkedLocalAxis K v i 0} : Set (B K v i)))⁰ := by
  let I : Ideal (B K v i) := Ideal.span (Set.singleton (originalCobleDVRGenericMarkedLocalAxis K v i 0))
  let b := originalCobleDVRGenericMarkedLocalAxis K v i 1
  let q := Ideal.Quotient.mk I
  apply mem_nonZeroDivisors_iff_left.mpr
  intro x hx
  obtain ⟨x',rfl⟩ := Ideal.Quotient.mk_surjective x
  have he : q (b*x')=0 := (map_mul q _ _).trans hx
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr
    (local_second_axis_regular_mod_first K v i x' ((Ideal.Quotient.eq_zero_iff_mem).mp he))

end EPIPaperISexticProj.E0AlgebraicSpecialization
