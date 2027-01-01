import EPIPaperICommonNodeCharacterEquivalence

/-! I, §7.1. Compute the special-fibre map induced by substituting u=x^m, v=w^m and identify its image with the fixed subring. -/

namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m r d : ℕ} {ξ : K}

section
/-! The normalization coordinates u and v pull back to x^m and w^m. Compute the induced special-fibre ring map from the actual two-variable substitution. -/
theorem branch_expand (hm : m ≠ 0) (i : Fin 2) (f : CompletedChart K) :
    branch K i (MvPowerSeries.expand m hm f) = PowerSeries.expand m hm (branch K i f) := by
  ext n
  rw [branch_coeff]
  by_cases h : m ∣ n
  · obtain ⟨d,rfl⟩ := h
    have e : Finsupp.single i (m*d) = m • Finsupp.single i d := by
      rw [Finsupp.smul_single,smul_eq_mul]
    rw [e,MvPowerSeries.coeff_expand_smul,PowerSeries.coeff_expand_mul,branch_coeff]
  rw [MvPowerSeries.coeff_expand_of_not_dvd m hm f (i:=i)
    (by rw [Finsupp.single_eq_same];exact h),PowerSeries.coeff_expand_of_not_dvd _ _ _ h]

theorem expand_parameter (hm : m ≠ 0) :
    MvPowerSeries.expand m hm (parameter K) = parameter K ^ m := by
  simp only [parameter,map_mul,MvPowerSeries.expand_X,mul_pow]

def nodeCover (K : Type*) [Field K] (hm : m ≠ 0) :
    SpecialChart K →ₐ[K] SpecialChart K :=
  Ideal.Quotient.liftₐ (Ideal.span {parameter K})
    ((Ideal.Quotient.mkₐ K _).comp (MvPowerSeries.expand m hm)) (by
      intro f hf
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hf
      change specialize K (MvPowerSeries.expand m hm (parameter K * y)) = 0
      rw [map_mul,expand_parameter]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ hm) _)))

theorem nodeCover_mk (hm : m ≠ 0) (f : CompletedChart K) :
    nodeCover K hm (specialize K f) = specialize K (MvPowerSeries.expand m hm f) := rfl

theorem nodeCover_branch (hm : m ≠ 0) (i : Fin 2) (u : SpecialChart K) :
    nodeBranch K i (nodeCover K hm u) = PowerSeries.expand m hm (nodeBranch K i u) := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective u
  exact branch_expand hm i f
end

section
/-! The power map identifies the entire coarse node ring with the fixed subring of the cyclic special chart. -/
variable (hm : m ≠ 0)

theorem expand_injective :
    Function.Injective (PowerSeries.expand m hm : PowerSeries K →ₐ[K] PowerSeries K) := by
  intro a b e
  ext i
  simpa only [PowerSeries.coeff_expand_mul] using congrArg (PowerSeries.coeff (m*i)) e

theorem nodeCover_injective : Function.Injective (nodeCover K hm) := by
  intro a b e
  have l (i : Fin 2) : nodeBranch K i a = nodeBranch K i b := by
    apply expand_injective hm
    rw [← nodeCover_branch,← nodeCover_branch,e]
  exact nodeBranch_ext (l 0) (l 1)

theorem nodeCover_exists_iff (h : IsPrimitiveRoot ξ m) (t : SpecialChart K) :
    (∃ a, nodeCover K hm a = t) ↔ t ∈ weightSpace h hm 0 := by
  have e (p : PowerSeries K) : regular hm 0 p = PowerSeries.expand m hm p := by
    rw [regular,pow_zero,one_mul]
  have y := Nat.pos_of_ne_zero hm
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨v,hv⟩ := (image_coarsePair h hm y y (dvd_zero m)
      (nodeBranch K 0 a,nodeBranch K 1 a)).mpr (fun _ => same_constant a)
    obtain ⟨p,q⟩ := (coarsePair_iff h hm y y (dvd_zero m) v _).mp hv
    have r : v.val = nodeCover K hm a := nodeBranch_ext
      (p.trans ((e _).trans (nodeCover_branch hm 0 a).symm))
      (q.trans ((e _).trans (nodeCover_branch hm 1 a).symm))
    exact r ▸ v.property
  intro z
  let v : weightSpace h hm 0 := ⟨t,z⟩
  let p := coarsePair h hm y y (dvd_zero m) v
  have u : p.1.constantCoeff = p.2.constantCoeff :=
    (image_coarsePair h hm y y (dvd_zero m) p).mp ⟨v,rfl⟩ rfl
  have w : p ∈ Set.range (specialBranches K) := by
    rw [specialBranches_range]
    exact u
  obtain ⟨a,l⟩ := w
  have l' : (nodeBranch K 0 a,nodeBranch K 1 a) = p := by
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact l
  obtain ⟨b,c⟩ := coarsePair_spec h hm y y (dvd_zero m) v
  refine ⟨a,nodeBranch_ext ?_ ?_⟩
  · rw [nodeCover_branch,show nodeBranch K 0 a = p.1 from congrArg Prod.fst l']
    exact (e _).symm.trans b.symm
  rw [nodeCover_branch,show nodeBranch K 1 a = p.2 from congrArg Prod.snd l']
  exact (e _).symm.trans c.symm
end

end
end EPI.Incidence.Coble.TwistedNode
