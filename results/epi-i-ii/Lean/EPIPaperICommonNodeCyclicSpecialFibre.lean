import EPIPaperICommonNodeFrameTargets

/-! I, §7.1. The actual cyclic action on the nodal ring and the linear decoding of the two branch expansions from a quotient eigenvector. -/

namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m r d : ℕ} {ξ : K}

section
/-! Both actual branch restrictions and the diagonal character action descend as algebra maps to the nodal quotient. -/
def regAction (ξ : K) : CompletedChart K →ₐ[K] CompletedChart K where
  __ := cyclicAction ξ
  commutes' t := by
    apply MvPowerSeries.ext
    intro i
    change MvPowerSeries.coeff i (cyclicAction ξ _) = _
    rw [cyclicAction_coeff,MvPowerSeries.algebraMap_apply]
    by_cases h : i = 0
    · simp [h]
    · simp [MvPowerSeries.coeff_C,h]

def nodeBranch (K : Type*) [Field K] (i : Fin 2) : SpecialChart K →ₐ[K] PowerSeries K :=
  Ideal.Quotient.liftₐ (Ideal.span {parameter K}) (branch K i) (by
    intro f hf
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul,parameter_branch_zero,zero_mul])

def nodeAction (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) :
    SpecialChart K →ₐ[K] SpecialChart K :=
  Ideal.Quotient.liftₐ (Ideal.span {parameter K})
    ((Ideal.Quotient.mkₐ K _).comp (regAction ξ)) (by
      intro f hf
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hf
      change specialize K (cyclicAction ξ (parameter K * y)) = 0
      rw [map_mul,cyclic_parameter_invariant h hm]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨_,rfl⟩))

theorem nodeBranch_mk (i : Fin 2) (l : CompletedChart K) :
    nodeBranch K i (specialize K l) = branch K i l := rfl

theorem nodeAction_mk (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (l : CompletedChart K) :
    nodeAction h hm (specialize K l) = specialize K (cyclicAction ξ l) := rfl
end

section
/-! Character membership of an element of the actual special ring is detected on the two branches. -/
variable (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0)

theorem nodeBranch_ext {u v : SpecialChart K}
    (l : nodeBranch K 0 u = nodeBranch K 0 v) (r : nodeBranch K 1 u = nodeBranch K 1 v) :
    u = v := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective v
  apply specialBranches_injective K
  exact Prod.ext l r

theorem branch_action (i : Fin 2) (v : SpecialChart K) :
    nodeBranch K i (nodeAction h hm v) =
      PowerSeries.rescale (cyclicScalars ξ i) (nodeBranch K i v) := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective v
  exact cyclic_branch_naturality ξ i x

def weightSpace (r : ℕ) : Submodule K (SpecialChart K) :=
  LinearMap.ker ((nodeAction h hm).toLinearMap - ξ ^ r • LinearMap.id)

theorem mem_weightSpace (v : SpecialChart K) :
    v ∈ weightSpace h hm r ↔ nodeAction h hm v = ξ ^ r • v :=
  (LinearMap.mem_ker (f := (nodeAction h hm).toLinearMap - ξ ^ r • LinearMap.id)).trans
    sub_eq_zero
end

section
/-! Take the two reflections of the eigenvalue on the branches and recover the coarse power series uniquely from every quotient eigenvector. -/
variable (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (hr : r < m) (hd : d < m)
    (bal : m ∣ r + d)

theorem weight_branches (v : SpecialChart K) :
    v ∈ weightSpace h hm r ↔
      PowerSeries.rescale ξ (nodeBranch K 0 v) = ξ ^ r • nodeBranch K 0 v ∧
      PowerSeries.rescale ξ⁻¹ (nodeBranch K 1 v) = ξ ^ r • nodeBranch K 1 v := by
  rw [mem_weightSpace]
  have a (i : Fin 2) : nodeBranch K i (nodeAction h hm v) = nodeBranch K i (ξ ^ r • v) ↔
      PowerSeries.rescale (cyclicScalars ξ i) (nodeBranch K i v) =
        ξ ^ r • nodeBranch K i v := by
    rw [branch_action,map_smul]
  constructor
  · intro q
    exact ⟨(a 0).mp (congrArg _ q),(a 1).mp (congrArg _ q)⟩
  · rintro ⟨l,k⟩
    exact nodeBranch_ext ((a 0).mpr l) ((a 1).mpr k)

include h bal in
theorem balanced_power : (ξ⁻¹) ^ d = ξ ^ r := by
  have e : ξ ^ r * ξ ^ d = 1 := by
    obtain ⟨k,t⟩ := bal
    rw [← pow_add,t,pow_mul,h.pow_eq_one,one_pow]
  rw [inv_pow,← eq_inv_of_mul_eq_one_left e]

include hr hd bal in
theorem expansion_pair (v : weightSpace h hm r) :
    (∃! f, nodeBranch K 0 v.val = regular hm r f) ∧
    (∃! g, nodeBranch K 1 v.val = regular hm d g) := by
  obtain ⟨l,u⟩ := (weight_branches h hm _).mp v.property
  rw [← balanced_power h bal] at u
  exact ⟨(branch_character_expansion h hm hr _).mp l,
    (branch_character_expansion h.inv hm hd _).mp u⟩
end

section
/-! Unique decoding of regular character expansions is linear, including over the trivial-character subspace. -/
def regularLinear (hm : m ≠ 0) (r : ℕ) : PowerSeries K →ₗ[K] PowerSeries K where
  toFun := regular hm r
  map_add' x y := by rw [regular,regular,regular,map_add,mul_add]
  map_smul' c x := by
    change regular hm r (c • x) = c • regular hm r x
    rw [regular,regular,map_smul,mul_smul_comm]

variable {M : Type*} [AddCommGroup M] [Module K M]
    {hm : m ≠ 0} (a : M →ₗ[K] PowerSeries K)
    (p : ∀ v, ∃! f, a v = regular hm r f)

def decode : M →ₗ[K] PowerSeries K where
  toFun v := (p v).exists.choose
  map_add' v w := by
    apply (p (v+w)).unique (p (v+w)).exists.choose_spec
    change a (v+w) = regularLinear hm r (_ + _)
    rw [map_add,map_add]
    exact congrArg₂ (· + ·) (p v).exists.choose_spec (p w).exists.choose_spec
  map_smul' c v := by
    apply (p (c • v)).unique (p (c • v)).exists.choose_spec
    change a (c • v) = regularLinear hm r (c • _)
    rw [map_smul,map_smul]
    exact congrArg (fun s : PowerSeries K => c • s) (p v).exists.choose_spec

theorem decode_apply (v : M) : a v = regular hm r (decode a p v) :=
  (p v).exists.choose_spec
end

end
end EPI.Incidence.Coble.TwistedNode
