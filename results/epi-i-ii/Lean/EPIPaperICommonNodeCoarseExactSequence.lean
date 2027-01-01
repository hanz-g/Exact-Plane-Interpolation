import EPIPaperICommonNodeCoarseModules
import EPIPaperICommonNodeConductorQuotient
import Mathlib.RingTheory.Finiteness.Prod

/-! I, §§7.1 and 7.5. A finite mixed frame has a linear inclusion in the two branch modules over the coarse local ring, with one residue field of cokernel for each invariant position. -/

namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m r d : ℕ} {ξ : K}

section
/-! Over the completed coarse node the full restriction, including the permutations and all changes of branch frames by units, is a linear injection. -/
attribute [local instance] weightModule normalizationModule
variable {ι : Type*} (s : NodeFrame K ι)

def extendPair (K ι : Type*) [Field K] : SpecialChart K →+* PairOfGerms K ι :=
  (RingHom.pi (fun _ => (nodeBranch K 0).toRingHom)).prod
    (RingHom.pi (fun _ => (nodeBranch K 1).toRingHom))

@[instance_reducible] def pairModule (K ι : Type*) [Field K] :
    Module (SpecialChart K) (PairOfGerms K ι) :=
  Module.compHom _ (extendPair K ι)

attribute [local instance] pairModule

theorem pair_smul (a : SpecialChart K) (p : PairOfGerms K ι) :
    a • p = (fun i => nodeBranch K 0 a * p.1 i,fun i => nodeBranch K 1 a * p.2 i) := rfl

theorem EndFrame.scale (e : EndFrame K ι) (a : PowerSeries K) (f : ι → PowerSeries K)
    (i : ι) : e.read (fun j => a * f j) i = a * e.read f i :=
  mul_left_comm _ _ _

theorem NodeFrame.frame_smul (a : SpecialChart K) (p : PairOfGerms K ι) :
    s.frameEquiv (a • p) = a • s.frameEquiv p := by
  funext i
  rw [Pi.smul_apply,normalization_smul,pair_smul]
  exact Prod.ext (s.left.scale _ _ _) (s.right.scale _ _ _)

theorem NodeFrame.read_smul (a : SpecialChart K) (u : s.LocalSections) :
    s.readSeries (a • u) = a • s.readSeries u := by
  apply s.frameEquiv.injective
  rw [s.frame_smul]
  change s.frameEquiv (s.frameEquiv.symm (s.readAligned _)) =
    a • s.frameEquiv (s.frameEquiv.symm (s.readAligned u))
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact funext fun i => coarsePair_smul s.h s.hm (s.hr i) (s.hd i) (s.balance i) a (u i)

def NodeFrame.coarseLinear : s.LocalSections →ₗ[SpecialChart K] PairOfGerms K ι where
  toFun := s.readSeries
  map_add' := map_add _
  map_smul' := s.read_smul

theorem NodeFrame.coarseLinear_injective : Function.Injective s.coarseLinear :=
  s.readSeries_injective
end

section
/-! Compute the cokernel as an actual module over the singular local ring. Its only summands are residue fields for the invariant positions. -/
attribute [local instance] weightModule normalizationModule pairModule
variable {ι : Type*} (s : NodeFrame K ι)

def nodeValue (K : Type*) [Field K] : SpecialChart K →+* K :=
  PowerSeries.constantCoeff.comp (nodeBranch K 0).toRingHom

@[instance_reducible] def residueColumns (K ι : Type*) [Field K] :
    Module (SpecialChart K) (ι → K) := Module.compHom _ (nodeValue K)

attribute [local instance] residueColumns

theorem difference_smul (a : SpecialChart K) (p : PowerSeries K × PowerSeries K) :
    difference K (a • p) = nodeValue K a * difference K p := by
  rw [normalization_smul]
  change PowerSeries.constantCoeff (nodeBranch K 0 a * p.1) -
    PowerSeries.constantCoeff (nodeBranch K 1 a * p.2) =
    (nodeBranch K 0 a).constantCoeff * (p.1.constantCoeff-p.2.constantCoeff)
  rw [map_mul,map_mul,← same_constant,mul_sub]

def NodeFrame.jumpLinear : PairOfGerms K ι →ₗ[SpecialChart K] (s.Fixed → K) where
  toFun := s.mismatch
  map_add' := map_add _
  map_smul' a p := by
    funext i
    change difference K (s.frameEquiv (a • p) i.val) = nodeValue K a * difference K (s.frameEquiv p i.val)
    rw [s.frame_smul,Pi.smul_apply,difference_smul]

theorem NodeFrame.jumpLinear_surjective : Function.Surjective s.jumpLinear :=
  s.mismatch_surjective

theorem NodeFrame.coarse_range :
    LinearMap.range s.coarseLinear = LinearMap.ker s.jumpLinear := by
  ext x
  change x ∈ LinearMap.range s.readSeries ↔ x ∈ LinearMap.ker s.mismatch
  rw [s.range_readSeries]

def NodeFrame.coarseCokernel :
    (PairOfGerms K ι ⧸ LinearMap.range s.coarseLinear) ≃ₗ[SpecialChart K] (s.Fixed → K) :=
  (Submodule.quotEquivOfEq _ _ s.coarse_range).trans
    (s.jumpLinear.quotKerEquivOfSurjective s.jumpLinear_surjective)

def NodeFrame.coarseEquiv (w : ∀ i, s.R i ≠ 0) :
    s.LocalSections ≃ₗ[SpecialChart K] PairOfGerms K ι :=
  LinearEquiv.ofBijective s.coarseLinear (s.seriesEquiv w).bijective
end

section
/-! The normalization is two-generated over the coarse node. Every character module, hence every finite mixed frame, is finite over that ring. -/
attribute [local instance] weightModule normalizationModule pairModule

theorem simultaneous_lift (p q : PowerSeries K) (e : p.constantCoeff = q.constantCoeff) :
    ∃ a : SpecialChart K, nodeBranch K 0 a = p ∧ nodeBranch K 1 a = q := by
  have x : (p,q) ∈ Set.range (specialBranches K) := by
    rw [specialBranches_range]
    exact e
  obtain ⟨a,h⟩ := x
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨specialize K f,congrArg Prod.fst h,congrArg Prod.snd h⟩

def generatePair (K : Type*) [Field K] :
    (SpecialChart K × SpecialChart K) →ₗ[SpecialChart K] (PowerSeries K × PowerSeries K) where
  toFun p := (nodeBranch K 0 p.1,nodeBranch K 1 p.2)
  map_add' a b := Prod.ext (map_add _ a.1 b.1) (map_add _ a.2 b.2)
  map_smul' a p := by
    rw [RingHom.id_apply,normalization_smul]
    exact Prod.ext (map_mul _ a p.1) (map_mul _ a p.2)

theorem generatePair_surjective : Function.Surjective (generatePair K) := by
  rintro ⟨p,q⟩
  obtain ⟨a,e,_⟩ := simultaneous_lift p (PowerSeries.C p.constantCoeff) (by simp)
  obtain ⟨b,_,f⟩ := simultaneous_lift (PowerSeries.C q.constantCoeff) q (by simp)
  exact ⟨(a,b),Prod.ext e f⟩

theorem normalization_finite (K : Type*) [Field K] :
    Module.Finite (SpecialChart K) (PowerSeries K × PowerSeries K) :=
  Module.Finite.of_surjective (generatePair K) generatePair_surjective

theorem weight_finite (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (hr : r < m)
    (hd : d < m) (bal : m ∣ r + d) :
    Module.Finite (SpecialChart K) (weightSpace h hm r) := by
  by_cases n : r = 0
  · subst r
    exact Module.Finite.of_surjective _ (invariantModuleEquiv h hm).surjective
  have := normalization_finite K
  let e := (normalizationEquiv h hm hr hd bal n).symm
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem NodeFrame.local_finite {ι : Type*} [Finite ι] (s : NodeFrame K ι) :
    Module.Finite (SpecialChart K) s.LocalSections := by
  have (i : ι) := weight_finite s.h s.hm (s.hr i) (s.hd i) (s.balance i)
  infer_instance
end

end
end EPI.Incidence.Coble.TwistedNode
