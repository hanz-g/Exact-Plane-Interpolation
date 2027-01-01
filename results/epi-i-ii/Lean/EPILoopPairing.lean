import EPI.CobleTable

/-! Ordering the seven long marks for any prescribed short pair, I §7.2. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble
namespace Slots

variable {s : Finset Ten} {n : ℕ}

def Inside (s : Finset Ten) (g : Fin n → Ten) : Prop :=
  Function.Injective g ∧ ∀ i, g i ∈ s

theorem add {g : Fin n → Ten} {x : Ten}
    (h : x ∈ s) (k : Inside (s.erase x) g) : Inside s (Matrix.vecCons x g) := by
  constructor
  · apply Fin.cons_injective_of_injective _ k.1
    rintro ⟨i,r⟩
    exact (Finset.mem_erase.mp (k.2 i)).1 r
  · rw [Fin.forall_fin_succ]
    exact ⟨h,fun i => (Finset.mem_erase.mp (k.2 i)).2⟩

theorem pick (w : Ten → ℤ) (d : ℕ) (t : 0 < d) (e : s.card = n+2) (l : d < n+2) :
    ∃ x y : Ten, ∃ u : Finset Ten, u.card = n ∧ w x % d = w y % d ∧
      ∀ g : Fin n → Ten, Inside u g → Inside s (Matrix.vecCons x (Matrix.vecCons y g)) := by
  let m (x : Ten) : Fin d :=
    ⟨(w x % d).toNat,by
      have := Int.emod_lt_of_pos (w x) (show 0 < (d:ℤ) by omega)
      omega⟩
  obtain ⟨x,h,y,k,b,z⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=m) (s:=s) (t:=Finset.univ) (by simpa only [Finset.card_univ,Fintype.card_fin,e] using l)
    (fun _ _ => Finset.mem_univ _)
  have j : y ∈ s.erase x := Finset.mem_erase.mpr ⟨b.symm,k⟩
  refine ⟨x,y,_,?_,?_,fun _ a => add h (add j a)⟩
  · rw [Finset.card_erase_of_mem j,Finset.card_erase_of_mem h,e];omega
  · have a := congrArg Fin.val z
    change (w x % d).toNat = (w y % d).toNat at a
    have := Int.emod_nonneg (w x) (show (d:ℤ) ≠ 0 by omega)
    have := Int.emod_nonneg (w y) (show (d:ℤ) ≠ 0 by omega)
    omega

end Slots

end
end EPI.Mixed
