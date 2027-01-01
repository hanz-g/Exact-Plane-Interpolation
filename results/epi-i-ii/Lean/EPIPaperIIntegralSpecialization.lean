import EPI.FastCurveIntegral

/-! I §3, reduction of the extending sections.
Normalize a primitive vector at a pivot, then remove that coordinate.
This proves preservation of dimension over the DVR directly. It does
not require an identification of restriction with all special sections. -/
namespace EPI.Incidence.Coble.IntegralSpecialization
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
variable {K ι : Type*} [Field K]

def cut (V : Submodule K (ι → K)) (i : ι) : Submodule K (ι → K) where
  carrier := {v | v ∈ V ∧ v i = 0}
  add_mem' := fun x y => ⟨V.add_mem x.1 y.1, by rw [Pi.add_apply,x.2,y.2,add_zero]⟩
  zero_mem' := ⟨V.zero_mem,rfl⟩
  smul_mem' c := fun x => ⟨V.smul_mem c x.1, by rw [Pi.smul_apply,x.2,smul_zero]⟩

theorem cut_rank [Fintype ι] {V : Submodule K (ι → K)}
    (i : ι) (x : ι → K) (hx : x ∈ V) (hi : x i = 1) :
    finrank K V = 1 + finrank K (cut V i) := by
  have n : x ≠ 0 := fun h => zero_ne_one ((congrFun h i).symm.trans hi)
  have d : Disjoint (Submodule.span K {x}) (cut V i) := by
    apply Submodule.disjoint_def.mpr
    intro z hz he
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    have e : (c • x) i = 0 := he.2
    rw [Pi.smul_apply,smul_eq_mul,hi,mul_one] at e
    rw [e,zero_smul]
  have u : Submodule.span K {x} ⊔ cut V i = V := by
    refine le_antisymm (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
      (fun _ h => h.1)) ?_
    intro v hv
    refine Submodule.mem_sup.mpr ⟨v i • x, Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,
      v-v i • x,⟨V.sub_mem hv (V.smul_mem _ hx),?_⟩,by abel⟩
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hi,mul_one,sub_self]
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {x}) (cut V i)
  rwa [u,d.eq_bot,finrank_bot,add_zero,finrank_span_singleton n] at eq

abbrev inc (K : Type*) [Field K] := algebraMap (PowerSeries K) (Laurent K)

def reduction (V : Submodule (Laurent K) (ι → Laurent K)) : Submodule K (ι → K) where
  carrier := {v | ∃ z : ι → PowerSeries K, inc K ∘ z ∈ V ∧ constantCoeff ∘ z = v}
  add_mem' := by
    rintro _ _ ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    refine ⟨z+w,?_,by ext; simp⟩
    rw [show inc K ∘ (z+w) = inc K ∘ z + inc K ∘ w by ext; simp]
    exact V.add_mem hz hw
  zero_mem' := ⟨0,by simp [Function.comp_def]; exact V.zero_mem,by ext; simp⟩
  smul_mem' := by
    rintro c _ ⟨z,hz,rfl⟩
    refine ⟨C c • z,?_,by ext; simp⟩
    rw [show inc K ∘ (C c • z) = inc K (C c) • (inc K ∘ z) by ext; simp]
    exact V.smul_mem _ hz

theorem reduction_cut (V : Submodule (Laurent K) (ι → Laurent K))
    (i : ι) (x : ι → PowerSeries K) (hx : inc K ∘ x ∈ V) (hi : x i = 1) :
    reduction (cut V i) = cut (reduction V) i := by
  apply le_antisymm
  · rintro _ ⟨z,⟨hz,hzi⟩,rfl⟩
    have e : z i = 0 := (laurent_inj K) (hzi.trans (map_zero _).symm)
    exact ⟨⟨z,hz,rfl⟩,by rw [Function.comp_apply,e,map_zero]⟩
  · rintro v ⟨⟨z,hz,rfl⟩,hv⟩
    refine ⟨z - z i • x,⟨?_,?_⟩,?_⟩
    · rw [show inc K ∘ (z - z i • x) = inc K ∘ z - inc K (z i) • (inc K ∘ x)
          by ext; simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_sub]]
      exact V.sub_mem hz (V.smul_mem _ hx)
    · simp [hi]
    · change constantCoeff (z i) = 0 at hv
      ext
      simp [hv]

theorem reduction_rank [Fintype ι] (V : Submodule (Laurent K) (ι → Laurent K)) :
    finrank K (reduction V) = finrank (Laurent K) V := by
  suffices t : ∀ n : ℕ, ∀ U : Submodule (Laurent K) (ι → Laurent K),
      finrank (Laurent K) U = n → finrank K (reduction U) = n from t _ V rfl
  intro n
  induction n with
  | zero =>
    intro U e
    have u : U = ⊥ := Submodule.finrank_eq_zero.mp e
    apply Submodule.finrank_eq_zero.mpr
    rw [eq_bot_iff]
    rintro v ⟨z,hz,rfl⟩
    rw [u,Submodule.mem_bot] at hz
    have f : z = 0 := funext fun i => (laurent_inj K) ((congrFun hz i).trans (map_zero _).symm)
    rw [f,Submodule.mem_bot]
    ext
    simp
  | succ n ih =>
    intro U e
    have ne : U ≠ ⊥ := fun z => by rw [z,finrank_bot] at e;omega
    obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    obtain ⟨c,x,t,i,hi⟩ := primitive_vector v nv
    have hx : inc K ∘ x ∈ U := (show inc K ∘ x = c • v from funext t).symm ▸ U.smul_mem c hv
    have hs : constantCoeff ∘ x ∈ reduction U := ⟨x,hx,rfl⟩
    have hj : (inc K ∘ x) i = 1 := by simp [hi]
    have hl := cut_rank i _ hx hj
    rw [cut_rank i _ hs (by simp [hi]),← reduction_cut U i x hx hi,ih _ (by omega)]
    omega

end
end EPI.Incidence.Coble.IntegralSpecialization
