import EPIPaperICommonNodeCoarseExactSequence

/-! I, §7.5. Multiplication by the smoothing parameter on each total character is injective, with quotient precisely the corresponding special module. -/

namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m r d : ℕ} {ξ : K}

section
/-! Every element of the eigenspace on the special node lifts through the total completed chart, in its own character. -/
variable (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0)

def completeWeight (ξ : K) (r : ℕ) : Submodule K (CompletedChart K) :=
  LinearMap.ker ((regAction ξ).toLinearMap - ξ ^ r • LinearMap.id)

theorem mem_completeWeight (f : CompletedChart K) :
    f ∈ completeWeight ξ r ↔ cyclicAction ξ f = ξ ^ r • f :=
  (LinearMap.mem_ker (f := (regAction ξ).toLinearMap - ξ ^ r • LinearMap.id)).trans
    sub_eq_zero

def restrictWeight (r : ℕ) : completeWeight ξ r →ₗ[K] weightSpace h hm r where
  toFun a := ⟨specialize K a.val,specialize_mem h hm ((mem_completeWeight _).mp a.property)⟩
  map_add' a b := Subtype.ext (map_add (specialize K) a.val b.val)
  map_smul' c a := Subtype.ext (map_smul (Ideal.Quotient.mkₐ K
    (Ideal.span {parameter K})) c a.val)

theorem restrictWeight_surjective (r : ℕ) : Function.Surjective (restrictWeight h hm r) := by
  intro v
  have y := (mem_weightSpace h hm _).mp v.property
  have z (i : Fin 2) : PowerSeries.rescale (cyclicScalars ξ i) (nodeBranch K i v.val) =
      ξ ^ r • nodeBranch K i v.val := by rw [← branch_action h hm i,y,map_smul]
  obtain ⟨l,hl,a,b⟩ := (character_specialization_surjective (r:=r) h hm
    (nodeBranch K 0 v.val) (nodeBranch K 1 v.val)).mpr ⟨z 0,z 1,same_constant v.val⟩
  exact ⟨⟨l,(mem_completeWeight l).mpr hl⟩,Subtype.ext (nodeBranch_ext a b)⟩
end

section
/-! Multiplication by the actual smoothing parameter is injective on each total character summand, with cokernel the special character module. -/
variable (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0)

include h hm in
theorem times_parameter_mem (f : completeWeight ξ r) :
    parameter K * f.val ∈ completeWeight ξ r := by
  rw [mem_completeWeight,map_mul,cyclic_parameter_invariant h hm,
    (mem_completeWeight _).mp f.property,mul_smul_comm]

def timesParameter (r : ℕ) : completeWeight ξ r →ₗ[K] completeWeight ξ r where
  toFun f := ⟨_,times_parameter_mem h hm f⟩
  map_add' f g := Subtype.ext (mul_add _ f.val g.val)
  map_smul' c f := Subtype.ext (mul_smul_comm c _ f.val)

theorem parameter_regular (K : Type*) [Field K] : parameter K ≠ 0 :=
  fun e => one_ne_zero (by
    simpa only [parameter_monomial,MvPowerSeries.coeff_monomial_same,map_zero] using
      congrArg (MvPowerSeries.coeff nodeIndex) e : (1:K) = 0)

theorem timesParameter_injective (r : ℕ) : Function.Injective (timesParameter h hm r) :=
  fun _ _ e => Subtype.ext (mul_left_cancel₀ (parameter_regular K) (congrArg Subtype.val e))

theorem restrictWeight_kernel (r : ℕ) :
    LinearMap.ker (restrictWeight h hm r) = LinearMap.range (timesParameter h hm r) := by
  ext f
  rw [LinearMap.mem_ker]
  constructor
  · intro e
    have y : specialize K f.val = 0 := congrArg Subtype.val e
    have z (i : Fin 2) : branch K i f.val = 0 :=
      (nodeBranch_mk _ _).symm.trans (by rw [y,map_zero])
    obtain ⟨g,w,k⟩ := (character_specialization_kernel (r:=r) h hm f.val
      ((mem_completeWeight _).mp f.property)).mp ⟨z 0,z 1⟩
    exact ⟨⟨g,(mem_completeWeight _).mpr w⟩,Subtype.ext k.symm⟩
  rintro ⟨g,rfl⟩
  apply Subtype.ext
  change specialize K (parameter K * g.val) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨g.val,rfl⟩)

def reduceEquiv (r : ℕ) :
    (completeWeight ξ r ⧸ LinearMap.range (timesParameter h hm r)) ≃ₗ[K] weightSpace h hm r :=
  (Submodule.quotEquivOfEq _ _ (restrictWeight_kernel h hm r).symm).trans
    ((restrictWeight h hm r).quotKerEquivOfSurjective (restrictWeight_surjective h hm r))
end

end
end EPI.Incidence.Coble.TwistedNode
