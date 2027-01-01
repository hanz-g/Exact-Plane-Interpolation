import EPIPaperICobleSecondNativeExceptionalPolynomialActualRatio

/-! Scheme-theoretic closure kernel of the punctured old chart inside the
actual native degree-one chart. The only regularity used is that of the
same g modulo the coefficient τ, as supplied by the selected pair. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open BiranII
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)

/-- The exact map defining D(g) inside the coefficient-zero cut on the
native chart at g: first cut τ, then localize at the original g. -/
abbrev nativeSecondOldPunctureRingHom :
    let B := actualReesChart I t
    let Jτ : Ideal B := Ideal.span (Set.singleton (algebraMap A B s.val))
    let C := B ⧸ Jτ
    let z : C := Ideal.Quotient.mk Jτ (algebraMap A B t.val)
    B →+* Localization.Away z := by
  let B := actualReesChart I t
  let Jτ : Ideal B := Ideal.span (Set.singleton (algebraMap A B s.val))
  let C := B ⧸ Jτ
  let z : C := Ideal.Quotient.mk Jτ (algebraMap A B t.val)
  exact (algebraMap C (Localization.Away z)).comp (Ideal.Quotient.mk Jτ)

theorem nativeSecondOldPuncture_closureKer
    (hr : ∀ a : A, t.val * a ∈ Ideal.span (Set.singleton s.val) →
      a ∈ Ideal.span (Set.singleton s.val))
    (F : (actualReesChart I t ⧸ Ideal.span (Set.singleton (reesChartRatio I t s))) ≃+*
      (A ⧸ Ideal.span (Set.singleton s.val)))
    (hBase : ∀ a : A,
      F (Ideal.Quotient.mk _ (algebraMap A (actualReesChart I t) a)) =
        Ideal.Quotient.mk (Ideal.span (Set.singleton s.val)) a) :
    (nativeSecondOldPunctureRingHom I t s).ker =
      Ideal.span (Set.singleton (reesChartRatio I t s)) := by
  let B := actualReesChart I t
  let u : B := algebraMap A B t.val
  let τ : B := algebraMap A B s.val
  let y : B := reesChartRatio I t s
  let J : Ideal B := Ideal.span (Set.singleton y)
  let M : Ideal A := Ideal.span (Set.singleton s.val)
  let K : Ideal B := Ideal.span (Set.singleton τ)
  let C := B ⧸ K
  let p : B →+* C := Ideal.Quotient.mk K
  let q : B →+* (B ⧸ J) := Ideal.Quotient.mk J
  let a : A →+* (A ⧸ M) := Ideal.Quotient.mk M
  let g₀ : C := p u
  let L := Localization.Away g₀
  let l : C →+* L := algebraMap C L
  let R : B →+* L := l.comp p
  let E : B →+* (A ⧸ M) := F.toRingHom.comp q
  have heq : u * y = τ := cobleSecondNativeChart_ratio_relation I t s
  have hτK : τ ∈ K := Ideal.mem_span_singleton_self τ
  have hKJ : K ≤ J := by
    apply Ideal.span_le.mpr
    intro z hz
    have hz' : z = τ := Set.mem_singleton_iff.mp hz
    exact Ideal.mem_span_singleton'.mpr ⟨u,heq.trans hz'.symm⟩
  have hReg : a t.val ∈ nonZeroDivisors (A ⧸ M) := by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro v hv
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective v
    change a t.val * a b = 0 at hv
    have hb : t.val * b ∈ M :=
      Ideal.Quotient.eq_zero_iff_mem.mp ((map_mul a _ _).trans hv)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hr b hb)
  change R.ker = J
  apply le_antisymm
  · intro x hx
    have hx' : l (p x) = 0 := RingHom.mem_ker.mp hx
    obtain ⟨d,hd⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g₀) L (p x)).mp hx'
    obtain ⟨n,hn⟩ := d.property
    have hn' : g₀ ^ n = (d : C) := hn
    have hz₀ : p (u ^ n * x) = 0 := by
      calc
        _ = p (u ^ n) * p x := map_mul p _ _
        _ = g₀ ^ n * p x := congrArg (fun b : C => b * p x) (map_pow p u n)
        _ = (d : C) * p x := congrArg (fun b : C => b * p x) hn'
        _ = 0 := hd
    have hzJ : u ^ n * x ∈ J := hKJ (Ideal.Quotient.eq_zero_iff_mem.mp hz₀)
    have hqJ : q (u ^ n * x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hzJ
    have hEz : E (u ^ n * x) = 0 := (congrArg F hqJ).trans (map_zero F)
    have hEu : E u = a t.val := hBase t.val
    have hprod : (a t.val) ^ n * E x = 0 := by
      calc
        _ = (E u) ^ n * E x := congrArg (fun z : A ⧸ M => z ^ n * E x) hEu.symm
        _ = E (u ^ n) * E x := congrArg (fun z : A ⧸ M => z * E x) (map_pow E u n).symm
        _ = E (u ^ n * x) := (map_mul E _ _).symm
        _ = 0 := hEz
    have hEx : E x = 0 := (mem_nonZeroDivisors_iff_left.mp (pow_mem hReg n)) _ hprod
    have hQx : q x = 0 := F.injective (hEx.trans (map_zero F).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hQx
  · apply Ideal.span_le.mpr
    intro x hx
    have hxy : x = y := Set.mem_singleton_iff.mp hx
    have hpτ : p τ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hτK
    have hRτ : R τ = 0 := (congrArg l hpτ).trans (map_zero l)
    have hRprod : R u * R y = 0 :=
      (map_mul R u y).symm.trans ((congrArg R heq).trans hRτ)
    have hU : IsUnit (R u) := by
      change IsUnit (algebraMap C L g₀)
      exact IsLocalization.Away.algebraMap_isUnit (S := L) g₀
    have hRy : R y = 0 := hU.mul_right_eq_zero.mp hRprod
    exact (congrArg R hxy).trans hRy

end EPIPaperI.CobleSecondBlowupChart
