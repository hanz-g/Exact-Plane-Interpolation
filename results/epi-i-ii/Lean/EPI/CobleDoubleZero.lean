import EPI.CobleFixedPart

/-! When the restrictions have minimal product dimension, the space of double zeros at the selected n points is one-dimensional. A single first derivative at each point suffices. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open Module
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T] {n : ℕ}
  {U V Y : Submodule K T} {E : Fin n → T →ₐ[K] K}

variable [IsDomain T] [Module.Finite K Y] {p : T}

theorem PencilData.simple (h : PencilData E U Y p) (i : Fin n) :
    ∃ δ : T →ₐ[K] D K, (∀ x, (δ x).fst = E i x) ∧ (δ p).snd ≠ 0 := by
  obtain ⟨δ,t,x,a,b,l⟩ := h.jets i
  obtain ⟨y,c,u⟩ := h.onto.interpolate (Pi.single i 1)
  have v (j) : E j (x*y) = 0 := by
    rw [map_mul,u]
    by_cases q : j = i
    · rw [q,b,zero_mul]
    simp [q]
  obtain ⟨z,_,e⟩ := h.divides (h.product _ a _ c) v
  refine ⟨δ,t,fun g => ?_⟩
  have r := congrArg (fun w => (δ w).snd) e
  simp only [deriv_product _ _ t,u,b,h.vanish,g,zero_mul,mul_zero,zero_add,add_zero,
    Pi.single_eq_same,one_mul] at r
  exact l r

variable [Module.Finite K U]

theorem PencilData.double (h : PencilData E U Y p) {f q : T}
    (t : f*q^2 ∈ Y) (z : ∀ i, E i q = 0) :
    ∃ c : K, f*q^2 = c • p^2 := by
  obtain ⟨u,l,a⟩ := h.divides t (fun i => by rw [map_mul,map_pow,z];simp)
  have d (i) : E i u = 0 := by
    obtain ⟨δ,v,w⟩ := h.simple i
    have r := congrArg (fun x => (δ x).snd) a
    simp only [pow_two,deriv_product _ _ v] at r
    simp [z,h.vanish] at r
    exact r.resolve_right w
  obtain ⟨c,g⟩ := h.scalar l d
  exact ⟨c,by rw [a,g,mul_smul_comm,pow_two]⟩

theorem PencilData.square [IsAlgClosed K] (h : PencilData E U Y p) {f q : T}
    (t : f*q^2 ∈ Y) (z : ∀ i, E i q = 0) :
    ∃ w ∈ U, f*q^2 = w^2 ∧ ∀ i, E i w = 0 := by
  obtain ⟨c,e⟩ := h.double t z
  obtain ⟨a,r⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  refine ⟨a • p,U.smul_mem a h.mem,?_,fun i => by rw [map_smul,h.vanish,smul_zero]⟩
  rw [smul_pow,r,e]

end
end EPI.Incidence.Coble
