import EPIPaperIDistinguishedFactor

/-! Top coefficients of compatible sections land in the indicated
twisted line. Their kernel consists exactly of the previous profile.
The image need not equal the entire space of sections of the line. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]

namespace FlagAtlas
variable (C : FlagAtlas K) {m : ℕ}

def lineSpace (m : ℕ) : Submodule K (∀ i, C.A i) where
  carrier := {v | (∀ i, v i ∈ C.I i m) ∧ ∀ e, C.dst e (v (C.toChart e)) =
    (C.line e : C.B e) * (C.src e (v (C.fromChart e)) * (C.c e : C.B e)^m)}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu,s⟩ ⟨hv,t⟩
    exact ⟨fun i => (C.I i m).add_mem (hu i) (hv i),fun e => by
      simp only [Pi.add_apply,map_add,s,t,add_mul,mul_add]⟩
  smul_mem' := by
    rintro r v ⟨hv,t⟩
    refine ⟨fun i => ?_,fun e => ?_⟩
    · simp only [Pi.smul_apply,Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (hv i)
    · simp only [Pi.smul_apply,map_smul,t,smul_mul_assoc,mul_smul_comm]

def highest (m : ℕ) : C.Family m →ₗ[K] (∀ i, C.A i) where
  toFun v i := v i (Fin.last m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem highest_mem (v : C.Family m) (h : v ∈ C.space m) :
    C.highest m v ∈ C.lineSpace m := by
  refine ⟨fun i => h.1 i (Fin.last m),fun e => ?_⟩
  have r := congrFun (h.2 e) (Fin.last m)
  simp only [cross,shift_last,Function.comp_apply] at r
  exact r

def restrictTop (m : ℕ) : C.space m →ₗ[K] C.lineSpace m :=
  ((C.highest m).comp (C.space m).subtype).codRestrict _
    (fun v => C.highest_mem v.val v.property)

theorem top_zero (v : C.Family (m+1)) :
    C.highest (m+1) v = 0 ↔ ∃ u : C.Family m, C.insert m u = v := by
  constructor
  · intro h
    refine ⟨fun i => Fin.init (v i),?_⟩
    funext i
    change appendZero (Fin.init (v i)) = v i
    have z : v i (Fin.last (m+1)) = 0 := congrFun h i
    unfold appendZero
    rw [← z,Fin.snoc_init_self]
  · rintro ⟨_,rfl⟩
    funext i
    change appendZero _ (Fin.last (m+1)) = 0
    simp [appendZero]

theorem kernel (m : ℕ) :
    LinearMap.ker (C.restrictTop (m+1)) = LinearMap.range (C.includeLower m) := by
  ext v
  rw [LinearMap.mem_ker,LinearMap.mem_range,Subtype.ext_iff]
  change C.highest (m+1) v.val = 0 ↔ _
  rw [C.top_zero]
  constructor
  · rintro ⟨u,e⟩
    refine ⟨⟨u,(C.insert_mem u).mp (e.symm ▸ v.property)⟩,Subtype.ext e⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u.val,rfl⟩

end FlagAtlas
end
end EPI.Incidence.Coble.TwoWeights
