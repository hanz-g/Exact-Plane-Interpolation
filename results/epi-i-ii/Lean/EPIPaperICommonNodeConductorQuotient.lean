import EPIPaperICommonNodeMixedReadout

/-! I, §§7.1, 7.5. Exactly one independent condition per trivial character, with no hypothesis that the characters are distinct. -/

namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m r d : ℕ} {ξ : K}

section
/-! Retain exactly the differences in the invariant positions. The resulting linear map is onto, in any frames on either side. -/
variable {ι : Type*} (s : NodeFrame K ι)

namespace NodeFrame

abbrev Fixed := {i : ι // s.R i = 0}

def mismatch : PairOfGerms K ι →ₗ[K] (s.Fixed → K) where
  toFun a i := difference K (s.frameEquiv a i.val)
  map_add' f g := by ext i; rw [map_add,Pi.add_apply,map_add,Pi.add_apply]
  map_smul' c f := by ext i; rw [map_smul,Pi.smul_apply,map_smul,RingHom.id_apply,Pi.smul_apply]

theorem mismatch_surjective : Function.Surjective s.mismatch := by
  intro v
  let g : ι → PowerSeries K × PowerSeries K :=
    fun i => (PowerSeries.C (if h : s.R i = 0 then v ⟨i,h⟩ else 0),0)
  refine ⟨s.frameEquiv.symm g,?_⟩
  ext i
  change difference K (s.frameEquiv (s.frameEquiv.symm g) i.val) = v i
  rw [LinearEquiv.apply_symm_apply]
  change (g i.val).1.constantCoeff - (g i.val).2.constantCoeff = v i
  simp [g,i.property]

end NodeFrame
end

section
/-! Exactness and the precise local loss of dimension, including mixed and repeated characters. -/
variable {ι : Type*} (s : NodeFrame K ι)

namespace NodeFrame

theorem range_readSeries : LinearMap.range s.readSeries = LinearMap.ker s.mismatch := by
  ext p
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨v,rfl⟩
    ext i
    change difference K (s.frameEquiv (s.frameEquiv.symm (s.readAligned v)) i.val) = 0
    rw [LinearEquiv.apply_symm_apply]
    have a := (image_coarsePair s.h s.hm (s.hr i.val) (s.hd i.val) (s.balance i.val)
      (s.readAligned v i.val)).mp ⟨v i.val,rfl⟩
    exact sub_eq_zero.mpr (a i.property)
  · intro e
    have a (i : ι) : ∃ v : weightSpace s.h s.hm (s.R i),
        coarsePair s.h s.hm (s.hr i) (s.hd i) (s.balance i) v = s.frameEquiv p i := by
      apply (image_coarsePair s.h s.hm (s.hr i) (s.hd i) (s.balance i) _).mpr
      intro z
      exact sub_eq_zero.mp (congrFun e ⟨i,z⟩)
    choose v hv using a
    refine ⟨v,?_⟩
    change s.frameEquiv.symm (s.readAligned v) = p
    rw [LinearEquiv.symm_apply_eq]
    exact funext hv

def obstructionEquiv :
    (PairOfGerms K ι ⧸ LinearMap.range s.readSeries) ≃ₗ[K] (s.Fixed → K) :=
  (Submodule.quotEquivOfEq _ _ s.range_readSeries).trans
    (s.mismatch.quotKerEquivOfSurjective s.mismatch_surjective)

theorem local_codimension [Fintype ι] :
    Module.finrank K (PairOfGerms K ι ⧸ LinearMap.range s.readSeries) = Fintype.card s.Fixed :=
  s.obstructionEquiv.finrank_eq.trans (Module.finrank_pi _)

end NodeFrame
end

section
/-! With no invariant position the same linear readout is an equivalence, and the inverse gives exactly the section obtained by descent. -/
variable {ι : Type*} (s : NodeFrame K ι)

namespace NodeFrame

def seriesEquiv (w : ∀ i, s.R i ≠ 0) :
    s.LocalSections ≃ₗ[K] PairOfGerms K ι :=
  LinearEquiv.ofBijective s.readSeries ⟨s.readSeries_injective, fun p => by
    change p ∈ LinearMap.range s.readSeries
    rw [s.range_readSeries,LinearMap.mem_ker]
    exact funext fun i => (w i.val i.property).elim⟩

theorem read_iff (w : ∀ i, s.R i ≠ 0) (u : s.LocalSections) (f g : ι → PowerSeries K) :
    s.seriesEquiv w u = (f,g) ↔ s.OnNode f g (fun i => (u i).val) :=
  s.readSeries_iff u f g

end NodeFrame
end

end
end EPI.Incidence.Coble.TwistedNode
