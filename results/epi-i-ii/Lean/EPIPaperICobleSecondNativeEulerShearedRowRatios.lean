import EPIPaperISexticOriginalCobleDVRSecondActualWConormalRatioTransition

/-! The true corrected Euler rows on the existing native exceptional
g-chart. Their coefficients are the original A/I lifts, and addition
or subtraction holds in the literal native quotient ring. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open BiranII
set_option autoImplicit false
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (g t : actualReesIndex I)

private theorem tau_not_mem_radius_principal [Nontrivial (A ⧸ I)]
    (hReg : ∀ w : A, t.val * w ∈ Ideal.span (Set.singleton g.val) →
      w ∈ Ideal.span (Set.singleton g.val)) :
    t.val ∉ Ideal.span (Set.singleton g.val) := by
  intro ht
  have hI : Ideal.span (Set.singleton g.val) ≤ I := Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr g.property.1)
  have h₁ := hI (hReg 1 ((congrArg (fun w : A => w ∈ Ideal.span (Set.singleton g.val))
    (mul_one t.val)).mpr ht))
  let q := Ideal.Quotient.mk I
  exact one_ne_zero ((map_one q).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h₁))

theorem finiteEuler_row_nonzero_of_regular [Nontrivial (A ⧸ I)]
    (hReg : ∀ w : A, t.val * w ∈ Ideal.span (Set.singleton g.val) →
      w ∈ Ideal.span (Set.singleton g.val)) (δ : A) : t.val + δ*g.val ≠ 0 := by
  intro h
  let L := Ideal.span (Set.singleton g.val)
  have hg : g.val ∈ L := Ideal.subset_span (Set.mem_singleton _)
  have he : t.val = -(δ*g.val) := calc
    _ = (t.val + δ*g.val) - δ*g.val := by ring
    _ = _ := by rw [h,zero_sub]
  exact tau_not_mem_radius_principal I g t hReg ((congrArg (fun w : A => w ∈ L) he).mpr
    (L.neg_mem (L.mul_mem_left δ hg)))

theorem reciprocalEuler_row_nonzero_of_regular [Nontrivial (A ⧸ I)]
    (hReg : ∀ w : A, t.val * w ∈ Ideal.span (Set.singleton g.val) →
      w ∈ Ideal.span (Set.singleton g.val)) (δ : A) : δ*g.val-t.val ≠ 0 := by
  intro h
  let L := Ideal.span (Set.singleton g.val)
  have hg : g.val ∈ L := Ideal.subset_span (Set.mem_singleton _)
  have he : t.val = δ*g.val := (sub_eq_zero.mp h).symm
  exact tau_not_mem_radius_principal I g t hReg ((congrArg (fun w : A => w ∈ L) he).mpr
    (L.mul_mem_left δ hg))

def finiteEulerNativeRow (δ : A) (h : t.val+δ*g.val ≠ 0) : actualReesIndex I :=
  ⟨t.val+δ*g.val, I.add_mem t.property.1 (I.mul_mem_left δ g.property.1), h⟩

def reciprocalEulerNativeRow (δ : A) (h : δ*g.val-t.val ≠ 0) : actualReesIndex I :=
  ⟨δ*g.val-t.val, I.sub_mem (I.mul_mem_left δ g.property.1) t.property.1, h⟩

theorem actual_native_finite_Euler_row_ratio (δ : A) (h : t.val+δ*g.val ≠ 0) :
    nativeExceptionalChartQuotient I g (reesChartRatio I g (finiteEulerNativeRow I g t δ h)) =
      nativeExceptionalChartQuotient I g (reesChartRatio I g t) +
        nativeExceptionalChartBase I g (Ideal.Quotient.mk I δ) := by
  have hr : (finiteEulerNativeRow I g t δ h).val - (1*t.val+δ*g.val) ∈ I^2 := by
    change (t.val+δ*g.val)-(1*t.val+δ*g.val) ∈ I^2
    rw [one_mul,sub_self]
    exact (I^2).zero_mem
  simpa only [map_one,one_mul] using
    nativeExceptional_ratio_changes_by_conormal_affine_transition I g t
      (finiteEulerNativeRow I g t δ h) 1 δ hr

theorem actual_native_reciprocal_Euler_row_ratio (δ : A) (h : δ*g.val-t.val ≠ 0) :
    nativeExceptionalChartQuotient I g (reesChartRatio I g (reciprocalEulerNativeRow I g t δ h)) =
      nativeExceptionalChartBase I g (Ideal.Quotient.mk I δ) -
        nativeExceptionalChartQuotient I g (reesChartRatio I g t) := by
  have hr : (reciprocalEulerNativeRow I g t δ h).val - ((-1)*t.val+δ*g.val) ∈ I^2 := by
    have he : (δ*g.val-t.val)-((-1)*t.val+δ*g.val) = 0 := by ring
    change (δ*g.val-t.val)-((-1)*t.val+δ*g.val) ∈ I^2
    rw [he]
    exact (I^2).zero_mem
  simpa only [map_neg,map_one,neg_mul,one_mul,sub_eq_add_neg,add_comm] using
    nativeExceptional_ratio_changes_by_conormal_affine_transition I g t
      (reciprocalEulerNativeRow I g t δ h) (-1) δ hr

end EPIPaperI.CobleSecondBlowupChart
