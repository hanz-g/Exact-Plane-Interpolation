import EPIPaperICommonNodeCyclicSpecialFibre

/-! I, §7.1. Compute the whole eigenmodule in characteristic coordinates. The invariant summand has the single independent constant-term equation, and all other summands have independent germs. -/

namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m r d : ℕ} {ξ : K}

section
/-! Read the two genuine coarse series of a quotient eigenvector. Injectivity uses only that the two branches cover the node. -/
variable (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (hr : r < m) (hd : d < m)
    (bal : m ∣ r + d)

def coarsePair : weightSpace h hm r →ₗ[K] PowerSeries K × PowerSeries K :=
  (decode ((nodeBranch K 0).toLinearMap.comp (weightSpace h hm r).subtype)
    (hm:=hm) (r:=r) (fun v => (expansion_pair h hm hr hd bal v).1)).prod
  (decode ((nodeBranch K 1).toLinearMap.comp (weightSpace h hm r).subtype)
    (hm:=hm) (r:=d) (fun v => (expansion_pair h hm hr hd bal v).2))

theorem coarsePair_spec (v : weightSpace h hm r) :
    nodeBranch K 0 v.val = regular hm r (coarsePair h hm hr hd bal v).1 ∧
    nodeBranch K 1 v.val = regular hm d (coarsePair h hm hr hd bal v).2 :=
  ⟨(expansion_pair h hm hr hd bal v).1.exists.choose_spec,
    (expansion_pair h hm hr hd bal v).2.exists.choose_spec⟩

theorem coarsePair_iff (v : weightSpace h hm r) (p : PowerSeries K × PowerSeries K) :
    coarsePair h hm hr hd bal v = p ↔
      nodeBranch K 0 v.val = regular hm r p.1 ∧ nodeBranch K 1 v.val = regular hm d p.2 := by
  obtain ⟨l,u⟩ := coarsePair_spec h hm hr hd bal v
  obtain ⟨a,b⟩ := expansion_pair h hm hr hd bal v
  constructor
  · rintro rfl
    exact ⟨l,u⟩
  · rintro ⟨j,k⟩
    exact Prod.ext (a.unique l j) (b.unique u k)

theorem coarsePair_injective : Function.Injective (coarsePair h hm hr hd bal) := by
  intro v w e
  obtain ⟨l,u⟩ := (coarsePair_iff h hm hr hd bal v _).mp e
  obtain ⟨a,b⟩ := coarsePair_spec h hm hr hd bal w
  exact Subtype.ext (nodeBranch_ext (l.trans a.symm) (u.trans b.symm))
end

section
/-! On the trivial weight the coarse image is the equalizer of constant terms. Every other weight has the full product as image. -/
variable (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (hr : r < m) (hd : d < m)
    (bal : m ∣ r + d)

theorem same_constant (v : SpecialChart K) :
    (nodeBranch K 0 v).constantCoeff = (nodeBranch K 1 v).constantCoeff := by
  obtain ⟨l,rfl⟩ := Ideal.Quotient.mk_surjective v
  exact (branch_constant 0 l).trans (branch_constant 1 l).symm

theorem specialize_mem {l : CompletedChart K} (e : cyclicAction ξ l = ξ ^ r • l) :
    specialize K l ∈ weightSpace h hm r := by
  rw [mem_weightSpace,nodeAction_mk,e]
  exact map_smul (Ideal.Quotient.mkₐ K (Ideal.span {parameter K})) (ξ ^ r) l

theorem image_coarsePair (p : PowerSeries K × PowerSeries K) :
    p ∈ LinearMap.range (coarsePair h hm hr hd bal) ↔
      (r = 0 → p.1.constantCoeff = p.2.constantCoeff) := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨l,u⟩ := (coarsePair_iff h hm hr hd bal v _).mp hv
    apply (opposite_match hm hr hd bal _ _).mp
    rw [← l,← u,same_constant]
  · intro w
    obtain ⟨l,p₀,p₁,p₂⟩ := (chart_lift_iff h hm hr hd bal _ _).mpr w
    exact ⟨⟨_,specialize_mem h hm p₀⟩,
      (coarsePair_iff h hm hr hd bal _ _).mpr ⟨p₁,p₂⟩⟩
end

section
/-! The invariant equation has one-dimensional target and is onto. Its kernel is precisely the image of the invariant local ring. -/
def difference (K : Type*) [Field K] : (PowerSeries K × PowerSeries K) →ₗ[K] K where
  toFun p := p.1.constantCoeff - p.2.constantCoeff
  map_add' v w := by simp only [Prod.fst_add,Prod.snd_add,map_add]; abel
  map_smul' c v := by
    simp only [Prod.smul_fst,Prod.smul_snd,PowerSeries.constantCoeff_smul,RingHom.id_apply,
      smul_sub]

theorem difference_onto (K : Type*) [Field K] : Function.Surjective (difference K) := by
  intro c
  refine ⟨(PowerSeries.C c,0),?_⟩
  change PowerSeries.constantCoeff (PowerSeries.C c) - PowerSeries.constantCoeff 0 = c
  simp

variable (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0)

theorem invariant_range :
    LinearMap.range (coarsePair h hm (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hm)
      (dvd_zero m)) = LinearMap.ker (difference K) := by
  ext p
  rw [image_coarsePair,LinearMap.mem_ker]
  change (0 = (0:ℕ) → p.1.constantCoeff = p.2.constantCoeff) ↔
    p.1.constantCoeff - p.2.constantCoeff = 0
  simp [sub_eq_zero]

def invariantEquiv : weightSpace h hm 0 ≃ₗ[K] LinearMap.ker (difference K) :=
  (LinearEquiv.ofInjective _ (coarsePair_injective h hm (Nat.pos_of_ne_zero hm)
    (Nat.pos_of_ne_zero hm) (dvd_zero m))).trans
      (LinearEquiv.ofEq _ _ (invariant_range h hm))
end

section
/-! For every nontrivial index, a linear equivalence between the full quotient eigenspace and two independent coarse power series. -/
variable (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (hr : r < m) (hd : d < m)
    (bal : m ∣ r + d)

def freeEquiv (nr : r ≠ 0) :
    weightSpace h hm r ≃ₗ[K] (PowerSeries K × PowerSeries K) :=
  LinearEquiv.ofBijective (coarsePair h hm hr hd bal)
    ⟨coarsePair_injective h hm hr hd bal,fun p =>
      (image_coarsePair h hm hr hd bal p).mpr fun z => (nr z).elim⟩

theorem freeEquiv_apply (nr : r ≠ 0) (v : weightSpace h hm r) :
    freeEquiv h hm hr hd bal nr v = coarsePair h hm hr hd bal v := rfl

theorem freeEquiv_read (nr : r ≠ 0) (p : PowerSeries K × PowerSeries K) :
    let v := ((freeEquiv h hm hr hd bal nr).symm p).val
    nodeBranch K 0 v = regular hm r p.1 ∧ nodeBranch K 1 v = regular hm d p.2 :=
  (coarsePair_iff h hm hr hd bal _ _).mp
    ((freeEquiv h hm hr hd bal nr).apply_symm_apply p)
end

end
end EPI.Incidence.Coble.TwistedNode
