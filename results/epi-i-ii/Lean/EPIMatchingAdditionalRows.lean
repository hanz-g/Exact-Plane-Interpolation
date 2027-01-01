import EPIIncidenceRestriction
import EPIKernelPrincipalOpen

/-! Adding two variable constraint maps to a fixed linear system of matched triples. -/
namespace EPI.Incidence.Coble.TwoWeights.Matching
noncomputable section
set_option autoImplicit false
open LinearMap Module
variable {K X Y Z F G : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
  [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
variable (t : X →ₗ[K] F × G) (p : Y →ₗ[K] F) (q : Z →ₗ[K] G)
  (U : Submodule K Y) (V : Submodule K Z)

variable {L M : Type*} [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
  (A : Y →ₗ[K] L) (B : Z →ₗ[K] M)

def extra : solutions t p q U V →ₗ[K] L × M :=
  (A.prodMap B).comp ((LinearMap.snd K X (Y × Z)).comp (forget t p q U V))

theorem extra_dimension :
    finrank K (ker (extra t p q U V A B)) =
      finrank K (solutions t p q (U ⊓ ker A) (V ⊓ ker B)) := by
  let j := forget t p q U V
  have e : (ker (extra t p q U V A B)).map j =
      range (forget t p q (U ⊓ ker A) (V ⊓ ker B)) := by
    ext ⟨x,y,z⟩
    rw [forget_iff]
    constructor
    · rintro ⟨m,u,h⟩
      obtain ⟨g,i,k⟩ := (forget_iff t p q U V x y z).mp ⟨m,h⟩
      have d : (A.prodMap B) (j m).2 = 0 := mem_ker.mp u
      rw [h] at d
      exact ⟨g,⟨i,mem_ker.mpr (congrArg Prod.fst d)⟩,k,mem_ker.mpr (congrArg Prod.snd d)⟩
    · rintro ⟨g,⟨i,m⟩,k,n⟩
      obtain ⟨s,h⟩ := (forget_iff t p q U V x y z).mpr ⟨g,i,k⟩
      refine ⟨s,mem_ker.mpr ?_,h⟩
      change (A.prodMap B) (forget t p q U V s).2 = 0
      rw [h]
      exact Prod.ext (mem_ker.mp m) (mem_ker.mp n)
  rw [(Submodule.equivMapOfInjective j (forget_injective _ _ _ _ _) _).finrank_eq,e,
    finrank_range_of_inj (forget_injective _ _ _ _ _)]

end
end EPI.Incidence.Coble.TwoWeights.Matching
