import EPIEllipticSimpleIdeal

/-! At order n a principal rational point imposes at most n linear conditions, independently of smoothness. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false

open Finset Module LinearMap
variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A]
    {x : A} {I : Ideal A}

theorem SimpleIdeal.constraints (h : SimpleIdeal K I) (n : ℕ) :
    ∃ v : Fin n → A →ₗ[K] K, ∀ y, (∀ j, v j y = 0) → y ∈ I ^ n := by
  obtain ⟨p,t,d,f,e⟩ := h.division
  induction n with
  | zero => exact ⟨Fin.elim0,fun _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨v,m⟩ := ih
    refine ⟨Fin.cons p (fun j => (v j).comp d),?_⟩
    intro y s
    have a : p y = 0 := by simpa only [Fin.cons_zero] using s 0
    have b := m (d y) fun j => by simpa only [Fin.cons_succ,LinearMap.comp_apply] using s j.succ
    rw [e y,a,map_zero,zero_add,pow_succ']
    exact Ideal.mul_mem_mul f b

end
end EPI.Elliptic
