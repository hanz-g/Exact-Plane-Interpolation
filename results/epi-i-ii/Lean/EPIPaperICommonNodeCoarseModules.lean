import EPIPaperICommonNodePowerCover

/-! I, §7.1. Identify each character module over the full coarse node ring with either that ring or its normalization, compatibly with both branch readings. -/

namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m r d : ℕ} {ξ : K}

section
/-! Endow the quotient eigenspace and the normalization with their actual coarse node module structures. -/
variable (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0)

theorem nodeCover_fixed (a : SpecialChart K) :
    nodeAction h hm (nodeCover K hm a) = nodeCover K hm a := by
  have w := (nodeCover_exists_iff hm h _).mp ⟨a,rfl⟩
  rw [mem_weightSpace,pow_zero,one_smul] at w
  exact w

theorem stable_weight (a : SpecialChart K) (v : weightSpace h hm r) :
    nodeCover K hm a * v.val ∈ weightSpace h hm r := by
  rw [mem_weightSpace,map_mul,nodeCover_fixed,(mem_weightSpace h hm _).mp v.property,mul_smul_comm]

@[instance_reducible] def weightModule (r : ℕ) : Module (SpecialChart K) (weightSpace h hm r) where
  smul a v := ⟨_,stable_weight h hm a v⟩
  one_smul v := Subtype.ext (show nodeCover K hm 1 * v.val = v.val by rw [map_one,one_mul])
  mul_smul a b v := Subtype.ext (show nodeCover K hm (a*b) * v.val = nodeCover K hm a *
    (nodeCover K hm b * v.val) by rw [map_mul,mul_assoc])
  smul_zero a := Subtype.ext (show nodeCover K hm a * 0 = 0 by rw [mul_zero])
  smul_add a v w := Subtype.ext (show nodeCover K hm a * (v.val + w.val) =
    nodeCover K hm a * v.val + nodeCover K hm a * w.val by rw [mul_add])
  add_smul a b v := Subtype.ext (show nodeCover K hm (a+b) * v.val =
    nodeCover K hm a * v.val + nodeCover K hm b * v.val by rw [map_add,add_mul])
  zero_smul v := Subtype.ext (show nodeCover K hm 0 * v.val = 0 by rw [map_zero,zero_mul])

attribute [local instance] weightModule

theorem weight_smul (a : SpecialChart K) (v : weightSpace h hm r) :
    (a • v).val = nodeCover K hm a * v.val := rfl

@[instance_reducible] def normalizationModule (K : Type*) [Field K] :
    Module (SpecialChart K) (PowerSeries K × PowerSeries K) :=
  Module.compHom _ (specialBranches K)

attribute [local instance] normalizationModule

theorem normalization_smul (a : SpecialChart K) (v : PowerSeries K × PowerSeries K) :
    a • v = (nodeBranch K 0 a * v.1, nodeBranch K 1 a * v.2) := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl
end

section
/-! Read both branches linearly over the full coarse local ring. Nonzero characters give the normalization module. -/
attribute [local instance] weightModule normalizationModule
variable (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (hr : r < m) (hd : d < m)
    (bal : m ∣ r + d)

theorem regular_mul (a b : PowerSeries K) :
    regular hm r (a*b) = PowerSeries.expand m hm a * regular hm r b := by
  rw [regular,regular,map_mul,mul_left_comm]

theorem coarsePair_smul (a : SpecialChart K) (v : weightSpace h hm r) :
    coarsePair h hm hr hd bal (a • v) = a • coarsePair h hm hr hd bal v := by
  obtain ⟨u,w⟩ := coarsePair_spec h hm hr hd bal v
  rw [coarsePair_iff,normalization_smul,weight_smul]
  simp only [map_mul,nodeCover_branch,u,w,regular_mul,and_self]

def coarseRead :
    weightSpace h hm r →ₗ[SpecialChart K] (PowerSeries K × PowerSeries K) where
  toFun := coarsePair h hm hr hd bal
  map_add' := map_add _
  map_smul' := coarsePair_smul h hm hr hd bal

theorem coarseRead_injective : Function.Injective (coarseRead h hm hr hd bal) :=
  coarsePair_injective h hm hr hd bal

def normalizationEquiv (nr : r ≠ 0) :
    weightSpace h hm r ≃ₗ[SpecialChart K] (PowerSeries K × PowerSeries K) :=
  LinearEquiv.ofBijective (coarseRead h hm hr hd bal) (freeEquiv h hm hr hd bal nr).bijective

theorem normalizationEquiv_apply (nr : r ≠ 0) (v : weightSpace h hm r) :
    normalizationEquiv h hm hr hd bal nr v = coarsePair h hm hr hd bal v := rfl
end

section
/-! A trivial character is precisely a free rank-one module over the coarse local ring, with the natural restrictions to both branches. -/
attribute [local instance] weightModule normalizationModule
variable (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0)

def pullInvariant : SpecialChart K →ₗ[SpecialChart K] weightSpace h hm 0 where
  toFun a := ⟨nodeCover K hm a,(nodeCover_exists_iff hm h _).mp ⟨a,rfl⟩⟩
  map_add' a b := Subtype.ext (map_add (nodeCover K hm) a b)
  map_smul' a b := Subtype.ext (map_mul (nodeCover K hm) a b)

theorem pullInvariant_bijective : Function.Bijective (pullInvariant h hm) := by
  constructor
  · exact fun _ _ e => nodeCover_injective hm (congrArg Subtype.val e)
  intro v
  obtain ⟨a,u⟩ := (nodeCover_exists_iff hm h _).mpr v.property
  exact ⟨a,Subtype.ext u⟩

def invariantModuleEquiv : SpecialChart K ≃ₗ[SpecialChart K] weightSpace h hm 0 :=
  LinearEquiv.ofBijective _ (pullInvariant_bijective h hm)

theorem invariantModule_read (a : SpecialChart K) :
    coarseRead h hm (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hm) (dvd_zero m)
      (invariantModuleEquiv h hm a) = (nodeBranch K 0 a,nodeBranch K 1 a) := by
  apply (coarsePair_iff h hm (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hm)
    (dvd_zero m) _ _).mpr
  change nodeBranch K 0 (nodeCover K hm a) = regular hm 0 (nodeBranch K 0 a) ∧
    nodeBranch K 1 (nodeCover K hm a) = regular hm 0 (nodeBranch K 1 a)
  simp only [nodeCover_branch,regular,pow_zero,one_mul,and_self]
end

end
end EPI.Incidence.Coble.TwistedNode
