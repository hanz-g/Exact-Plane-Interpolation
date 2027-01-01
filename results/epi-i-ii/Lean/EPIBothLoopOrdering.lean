import EPILongLoopOrdering

/-! The long and short conditions hold for every common shift, independently of the degree. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble
namespace Slots

def short (a : Ten → ℤ) := a 8 + 2*a 9

def Good (w : Ten → ℤ) : Prop :=
  ∀ c : ℤ, (4 ∣ long (fun t => w t - c)) ∧ (3 ∣ short (fun t => w t - c))

theorem both (w : Ten → ℤ) (i : Ten) :
    ∃ σ : Equiv.Perm Ten, σ 0 = i ∧ Good (w ∘ σ) := by
  have sz : (Finset.univ.erase i).card = 9 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide +kernel
  let r (j : Ten) : Fin 3 := ⟨(w j % 3).toNat,by omega⟩
  obtain ⟨j,h,k,t,b,z⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=r) (s:=Finset.univ.erase i) (t:=Finset.univ)
    (by rw [sz,Finset.card_univ,Fintype.card_fin]; decide) (fun _ _ => Finset.mem_univ _)
  obtain ⟨σ,g,u,v,m⟩ := prescribed w (Finset.mem_erase.mp h).1 (Finset.mem_erase.mp t).1 b.symm
  refine ⟨σ,g,fun c => ⟨m c,?_⟩⟩
  have a := congrArg Fin.val z
  change (w j % 3).toNat = (w k % 3).toNat at a
  simp only [short,Function.comp_apply,u,v]
  omega

end Slots

end
end EPI.Mixed
