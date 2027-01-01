import EPIPaperICommonNodeCharacterEquivalence

/-! I, §7.1. Linear readout of all coarse series in arbitrary paired frames of a mixed-character bundle. Its defining equations agree with actual branch descent. -/

namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m r d : ℕ} {ξ : K}

section
/-! Permuting the columns and changing frames by arbitrary power-series units acts by a linear equivalence on the full space of germs. -/
variable {ι : Type*} (s : NodeFrame K ι)

def EndFrame.linear (e : EndFrame K ι) : (ι → PowerSeries K) ≃ₗ[K] (ι → PowerSeries K) where
  toFun := e.read
  invFun w i := ↑((e.scalar (e.perm.symm i))⁻¹) * w (e.perm.symm i)
  left_inv v := by ext i; simp [EndFrame.read]
  right_inv v := by ext i; simp [EndFrame.read]
  map_add' f g := by ext i; simp [EndFrame.read,mul_add]
  map_smul' c f := by ext i; simp [EndFrame.read]

abbrev NodeFrame.LocalSections := (i : ι) → weightSpace s.h s.hm (s.R i)

abbrev PairOfGerms (K : Type*) [Field K] (ι : Type*) :=
  (ι → PowerSeries K) × (ι → PowerSeries K)

def pairGerms (K : Type*) [Field K] (ι : Type*) :
    (ι → PowerSeries K × PowerSeries K) ≃ₗ[K] PairOfGerms K ι where
  toFun u := (fun i => (u i).1, fun i => (u i).2)
  invFun p i := (p.1 i,p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end

section
/-! Identify the completed-frame presentation by the two restriction equations alone, without assuming a simultaneous lift. -/
variable {ι : Type*} (s : NodeFrame K ι)

namespace NodeFrame

theorem onNode_iff (f g : ι → PowerSeries K) (v : ι → SpecialChart K) :
    s.OnNode f g v ↔
      ∀ i, nodeBranch K 0 (v i) = regular s.hm (s.R i) (s.left.read f i) ∧
        nodeBranch K 1 (v i) = regular s.hm (s.D i) (s.right.read g i) := by
  constructor
  · rintro ⟨l,a,t⟩ i
    rw [← t]
    exact (a i).2
  · intro h
    have c (i : ι) := (opposite_match s.hm (s.hr i) (s.hd i) (s.balance i)
      (s.left.read f i) (s.right.read g i)).mp
    have p (i : ι) := (chart_lift_iff s.h s.hm (s.hr i) (s.hd i) (s.balance i)
      (s.left.read f i) (s.right.read g i)).mpr (c i (by
        rw [← (h i).1,← (h i).2,same_constant]))
    choose l hl using p
    refine ⟨l,hl,fun i => nodeBranch_ext ?_ ?_⟩
    · exact (hl i).2.1.trans (h i).1.symm
    · exact (hl i).2.2.trans (h i).2.symm

end NodeFrame
end

section
/-! The simultaneous linear readout of a vector with possibly repeated and trivial characters is always injective. -/
variable {ι : Type*} (s : NodeFrame K ι)

namespace NodeFrame

def readAligned : s.LocalSections →ₗ[K] (ι → PowerSeries K × PowerSeries K) where
  toFun u i := coarsePair s.h s.hm (s.hr i) (s.hd i) (s.balance i) (u i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' c u := funext fun i => map_smul
    (coarsePair s.h s.hm (s.hr i) (s.hd i) (s.balance i)) c (u i)

def frameEquiv : PairOfGerms K ι ≃ₗ[K] (ι → PowerSeries K × PowerSeries K) :=
  (s.left.linear.prodCongr s.right.linear).trans (pairGerms K ι).symm

def readSeries : s.LocalSections →ₗ[K] PairOfGerms K ι :=
  s.frameEquiv.symm.toLinearMap.comp s.readAligned

theorem readSeries_injective : Function.Injective s.readSeries := by
  intro u v e
  have eq : s.readAligned u = s.readAligned v := s.frameEquiv.symm.injective e
  exact funext fun i => coarsePair_injective s.h s.hm (s.hr i) (s.hd i)
    (s.balance i) (congrFun eq i)

theorem readSeries_iff (u : s.LocalSections) (f g : ι → PowerSeries K) :
    s.readSeries u = (f,g) ↔ s.OnNode f g (fun i => (u i).val) := by
  rw [onNode_iff]
  change s.frameEquiv.symm (s.readAligned u) = (f,g) ↔ _
  rw [LinearEquiv.symm_apply_eq,funext_iff]
  exact forall_congr' fun i =>
    coarsePair_iff s.h s.hm (s.hr i) (s.hd i) (s.balance i) (u i)
      (s.left.read f i,s.right.read g i)

end NodeFrame
end

end
end EPI.Incidence.Coble.TwistedNode
