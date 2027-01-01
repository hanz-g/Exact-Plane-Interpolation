import EPI.CobleSelect

/-! With dimensions n+1 and 2n+1, the functions in the larger space vanishing at n interpolation points are exactly a fixed equation times the smaller space. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open Module
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T] {n : ℕ}
  {U V Y : Submodule K T} {E : Fin n → T →ₐ[K] K}

open LinearMap

structure PencilData (E : Fin n → T →ₐ[K] K) (U Y : Submodule K T) (p : T) : Prop where
  source : finrank K U = n+1
  target : finrank K Y = 2*n+1
  onto : Onto E U
  jets : ∀ i, SimpleAt (E i) U
  product : ∀ x ∈ U, ∀ y ∈ U, x*y ∈ Y
  mem : p ∈ U
  nz : p ≠ 0
  vanish : ∀ i, E i p = 0

variable {p : T}

theorem PencilData.target_onto (h : PencilData E U Y p) : Onto E Y := by
  obtain ⟨x,a,b⟩ := h.onto.interpolate (fun _ => 1)
  intro f
  obtain ⟨y,c,d⟩ := h.onto.interpolate f
  refine ⟨⟨x*y,h.product _ a _ c⟩,?_⟩
  funext i
  change E i (x*y) = f i
  rw [map_mul,b,d,one_mul]

variable [IsDomain T] [Module.Finite K U] [Module.Finite K Y]

omit [Module.Finite K U] in
theorem PencilData.divides (h : PencilData E U Y p)
    {y : T} (t : y ∈ Y) (a : ∀ i, E i y = 0) :
    ∃ u ∈ U, y = p*u := by
  let M : U →ₗ[K] Y := ((mulLeft K p).domRestrict _).codRestrict _
    (fun x => h.product _ h.mem _ x.property)
  have j : Function.Injective M := fun _ _ e =>
    Subtype.ext (mul_left_cancel₀ h.nz (congrArg Subtype.val e))
  have l : LinearMap.range M ≤ LinearMap.ker (values E Y) := by
    rintro _ ⟨x,rfl⟩
    rw [mem_ker]
    funext i
    change E i (p*x.val) = 0
    rw [map_mul,h.vanish,zero_mul]
  have z : LinearMap.range M = LinearMap.ker (values E Y) := by
    apply Submodule.eq_of_le_of_finrank_le l
    rw [finrank_range_of_inj j,h.source]
    have u := h.target_onto.dimension
    rw [h.target] at u
    omega
  have v : (⟨y,t⟩ : Y) ∈ LinearMap.range M := by
    rw [z,mem_ker]
    exact funext a
  obtain ⟨x,g⟩ := v
  exact ⟨x.val,x.property,congrArg Subtype.val g.symm⟩

omit [IsDomain T] [Module.Finite K Y] in
theorem PencilData.scalar (h : PencilData E U Y p)
    {x : T} (u : x ∈ U) (t : ∀ i, E i x = 0) :
    ∃ c : K, x = c • p := by
  let q : U := ⟨p,h.mem⟩
  have nq : q ≠ 0 := fun e => h.nz (congrArg Subtype.val e)
  have eq : K ∙ q = LinearMap.ker (values E U) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_singleton_le_iff_mem,mem_ker]
      exact funext h.vanish
    rw [finrank_span_singleton nq]
    have g := h.onto.dimension
    rw [h.source] at g
    omega
  have b : (⟨x,u⟩ : U) ∈ K ∙ q := by
    rw [eq,mem_ker]
    exact funext t
  obtain ⟨c,v⟩ := Submodule.mem_span_singleton.mp b
  exact ⟨c,congrArg Subtype.val v.symm⟩

end
end EPI.Incidence.Coble
