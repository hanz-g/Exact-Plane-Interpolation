import EPILoopPairing

/-! Ordering the seven long marks for any prescribed short pair, I §7.2. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble
namespace Slots

def long (a : Ten → ℤ) : ℤ :=
  a 1 + 2*a 2 + 3*a 3 + 4*a 4 + 5*a 5 + 6*a 6 + 7*a 7

def order : Ten → Ten := ![0,3,7,5,9,6,8,4,1,2]

theorem injective : Function.Injective order := by
  change ∀ x y : Ten, order x = order y → x = y
  decide +kernel

theorem prescribed (w : Ten → ℤ) {i j k : Ten} (e : j ≠ i) (f : k ≠ i) (h : k ≠ j) :
    ∃ σ : Equiv.Perm Ten, σ 0 = i ∧ σ 8 = j ∧ σ 9 = k ∧
       ∀ c : ℤ, 4 ∣ long (fun t => w (σ t) - c) := by
  have hi := Finset.mem_univ i
  have hj := Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩
  have hk := Finset.mem_erase.mpr ⟨h,Finset.mem_erase.mpr ⟨f,Finset.mem_univ _⟩⟩
  have sz : (((Finset.univ.erase i).erase j).erase k).card = 5 + 2 := by
    rw [Finset.card_erase_of_mem hk,Finset.card_erase_of_mem hj,Finset.card_erase_of_mem hi]
    decide +kernel
  obtain ⟨a,b,S,u,ab,r⟩ := pick w 4 (by decide) sz (by decide)
  obtain ⟨c,d,T,v,cd,t⟩ := pick (n:=3) w 4 (by decide) u (by decide)
  obtain ⟨x,y,U,l,xy,p⟩ := pick (n:=1) w 2 (by decide) v (by decide)
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  have one : Inside U ![z] := ⟨fun _ _ _ => Subsingleton.elim _ _,by
    rw [Fin.forall_fin_succ]; exact ⟨hz,fun a => a.elim0⟩⟩
  let g : Ten → Ten := ![i,j,k,a,b,c,d,x,y,z]
  have hg : Inside Finset.univ g :=
    add hi (add hj (add hk (r _ (t _ (p _ one)))))
  let σ := Equiv.ofBijective (g ∘ order)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hg.1.comp injective,rfl⟩)
  refine ⟨σ,rfl,rfl,rfl,?_⟩
  intro m
  change 4 ∣ w a-m + 2*(w x-m) + 3*(w c-m) + 4*(w z-m) + 5*(w d-m) +
    6*(w y-m) + 7*(w b-m)
  omega

end Slots

end
end EPI.Mixed
