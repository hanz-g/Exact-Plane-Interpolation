import EPIBothLoopOrdering
import EPI.FastContactsCycles

/-! Read the slot conditions on the original numbering of the marked surface. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble
namespace Slots

open FastContacts
def location : Ten → Ten := ![0,7,3,8,1,9,2,4,6,5]

theorem walk :
    (∀ i : Fin 7, longVertices ⟨2*(i.val+1),by omega⟩ =
      .inl (ordered (location ⟨i.val+1,by omega⟩))) ∧
    (∀ i : Fin 2, shortVertices ⟨2*(i.val+1),by omega⟩ =
      .inl (ordered (location ⟨i.val+8,by omega⟩))) := by
  decide +kernel

def positions : Equiv.Perm Ten :=
  Equiv.ofBijective location ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by
      change ∀ i j, location i = location j → i = j
      decide +kernel,rfl⟩)

def placed (w : Ten → ℤ) := Good (w ∘ positions)

theorem relabel (w : Ten → ℤ) :
    ∃ σ : Equiv.Perm Ten, σ 0 = 0 ∧ placed (w ∘ σ) := by
  obtain ⟨τ,e,g⟩ := both w 0
  refine ⟨positions.symm.trans τ,?_,?_⟩
  · change τ (positions.symm 0) = 0
    rw [show positions.symm 0 = 0 from positions.symm_apply_eq.mpr rfl,e]
  · simpa only [placed,Function.comp_def,Equiv.trans_apply,Equiv.symm_apply_apply] using g

end Slots

end
end EPI.Mixed
