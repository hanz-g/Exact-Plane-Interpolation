import EPI.CobleUnnodal

/-! Interpolation on an integral affine variety gives the product dimension inequality for two arbitrary nonzero spaces of functions. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open Module
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T] {n : ℕ}
  {U V Y : Submodule K T} {E : Fin n → T →ₐ[K] K}

open LinearMap
variable [IsDomain T]

omit [IsDomain T] in
theorem separating_points (h : ∀ x : T, x ≠ 0 → ∃ p : T →ₐ[K] K, p x ≠ 0)
    (u : n ≤ finrank K U) :
    ∃ E : Fin n → T →ₐ[K] K, Onto E U := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    obtain ⟨E,s⟩ := ih (by omega)
    obtain ⟨x,a,b,c⟩ := vanish E (show n < finrank K U from u)
    obtain ⟨p,j⟩ := h _ b
    exact ⟨Fin.cons p E,s.cons a c j⟩

theorem product_size [Module.Finite K Y]
    (u : Onto E U) (v : Onto E V) (l : n < finrank K U)
    (h : ∀ x ∈ U, ∀ y ∈ V, x*y ∈ Y) :
    n + finrank K V ≤ finrank K Y := by
  have r : Onto E Y := by
    obtain ⟨x,a,b⟩ := u.interpolate (fun _ => 1)
    intro f
    obtain ⟨y,c,d⟩ := v.interpolate f
    refine ⟨⟨x*y,h _ a _ c⟩,?_⟩
    funext i
    change E i (x*y) = f i
    rw [map_mul,b,d,one_mul]
  obtain ⟨p,a,b,c⟩ := vanish E l
  let M : V →ₗ[K] Y := ((mulLeft K p).domRestrict _).codRestrict _
    (fun x => h _ a _ x.property)
  have j : Function.Injective M := fun _ _ e =>
    Subtype.ext (mul_left_cancel₀ b (congrArg Subtype.val e))
  have w : LinearMap.range M ≤ LinearMap.ker (values E Y) := by
    rintro _ ⟨x,rfl⟩
    rw [mem_ker]
    funext i
    change E i (p*x.val) = 0
    rw [map_mul,c,zero_mul]
  have t := Submodule.finrank_mono w
  rw [finrank_range_of_inj j] at t
  exact (Nat.add_le_add_left t _).trans_eq r.dimension

theorem square_size [Module.Finite K Y]
    (g : ∀ x : T, x ≠ 0 → ∃ p : T →ₐ[K] K, p x ≠ 0)
    (h : ∀ x ∈ U, ∀ y ∈ U, x*y ∈ Y) :
    2 * finrank K U ≤ finrank K Y + 1 := by
  by_cases e : finrank K U = 0
  · simp [e]
  let n := finrank K U - 1
  have a : n < finrank K U := by unfold n;omega
  obtain ⟨E,t⟩ := separating_points g a.le
  have := product_size t t a h
  unfold n at *
  omega

end
end EPI.Incidence.Coble
