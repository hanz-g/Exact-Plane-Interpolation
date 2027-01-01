import EPI.TransverseTangent

/-! First-order Taylor expansion along one residue-field direction times an element of a nilpotent ideal. The error is in the product of that ideal with the augmentation ideal. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]

variable {ρ : A →+* K} {s : K →+* A} {w : A} {I : Ideal A}
variable {x y a b : A} {u v : D K}

structure Step (ρ : A →+* K) (s : K →+* A) (I : Ideal A) (w x y : A) (u : D K) : Prop where
  base : ρ x = u.fst
  endpt : ρ y = u.fst
  change : y - x ∈ I
  error : y - x - s u.snd * w ∈ RingHom.ker ρ * I

theorem Step.const (ρ : A →+* K) (s : K →+* A) (I : Ideal A) (w x : A) :
    Step ρ s I w x x (jet (ρ x) 0) := by
  refine ⟨rfl,rfl,?_,?_⟩ <;> simp

theorem Step.adjust (h : I ≤ RingHom.ker ρ) (t : w ∈ I) (s : K →+* A) (x : A) (a : K) :
    Step ρ s I w x (x + s a * w) (jet (ρ x) a) := by
  have k : ρ w = 0 := h t
  refine ⟨rfl,by simp [k],?_,?_⟩
  · rw [add_sub_cancel_left]
    exact Ideal.mul_mem_left _ _ t
  simp

theorem Step.add (h : Step ρ s I w x y u) (l : Step ρ s I w a b v) :
    Step ρ s I w (x+a) (y+b) (u+v) := by
  refine ⟨by simp [h.base,l.base],by simp [h.endpt,l.endpt],?_,?_⟩
  · rw [add_sub_add_comm]
    exact Ideal.add_mem _ h.change l.change
  rw [TrivSqZeroExt.snd_add,map_add,add_mul,add_sub_add_comm,add_sub_add_comm]
  exact Ideal.add_mem _ h.error l.error

theorem Step.mul (p : ∀ z, ρ (s z) = z)
    (h : Step ρ s I w x y u) (l : Step ρ s I w a b v) :
    Step ρ s I w (x*a) (y*b) (u*v) := by
  refine ⟨by simp [h.base,l.base],by simp [h.endpt,l.endpt],?_,?_⟩
  · rw [show y*b - x*a = y*(b-a) + (y-x)*a by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ l.change) (Ideal.mul_mem_right _ _ h.change)
  have t : y - s u.fst ∈ RingHom.ker ρ := by rw [RingHom.mem_ker,map_sub,h.endpt,p,sub_self]
  have z : a - s v.fst ∈ RingHom.ker ρ := by rw [RingHom.mem_ker,map_sub,l.base,p,sub_self]
  have k : (u*v).snd = u.fst*v.snd + u.snd*v.fst := rfl
  rw [k,map_add,map_mul,map_mul,show y*b - x*a - (s u.fst*s v.snd+s u.snd*s v.fst)*w =
    ((y - s u.fst)*(b-a) + (a-s v.fst)*(y-x)) +
    (s u.fst*(b-a-s v.snd*w)+s v.fst*(y-x-s u.snd*w)) by ring]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_mul t l.change) (Ideal.mul_mem_mul z h.change))
    (Ideal.add_mem _ (Ideal.mul_mem_left _ _ l.error) (Ideal.mul_mem_left _ _ h.error))

end
end EPI.Incidence.Implicit
