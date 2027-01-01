import EPI.CobleNef

/-! Product of two nonzero spaces of functions on an integral variety. No prescribed jets, positivity of degree or genus assumptions. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open Module
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T] {n : ℕ}
  {U V Y : Submodule K T} {E : Fin n → T →ₐ[K] K}

open LinearMap
variable [IsDomain T]

def Separates (K : Type*) [Field K] (T : Type*) [CommRing T] [Algebra K T] :=
  ∀ x : T, x ≠ 0 → ∃ p : T →ₐ[K] K, p x ≠ 0

theorem Separates.select (h : Separates K T) (u : n ≤ finrank K U)
    (v : n ≤ finrank K V) :
    ∃ E : Fin n → T →ₐ[K] K, Onto E U ∧ Onto E V := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,fun _ => ⟨0,Subsingleton.elim _ _⟩,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    obtain ⟨E,s,t⟩ := ih (by omega) (by omega)
    obtain ⟨x,a,b,c⟩ := vanish E (show n < finrank K U from u)
    obtain ⟨y,d,e,f⟩ := vanish E (show n < finrank K V from v)
    obtain ⟨p,j⟩ := h _ (mul_ne_zero b e)
    rw [map_mul,mul_ne_zero_iff] at j
    exact ⟨Fin.cons p E,s.cons a c j.1,t.cons d f j.2⟩

theorem Separates.product [Module.Finite K Y] (h : Separates K T)
    (x : 0 < finrank K U) (y : 0 < finrank K V) (m : ∀ u ∈ U, ∀ v ∈ V, u*v ∈ Y) :
    finrank K U + finrank K V ≤ finrank K Y + 1 := by
  let n := min (finrank K U) (finrank K V) - 1
  have p : n < finrank K U := by unfold n;omega
  have q : n < finrank K V := by unfold n;omega
  obtain ⟨E,s,t⟩ := h.select p.le q.le
  have a := product_size s t p m
  have b := product_size t s q (Y:=Y) (fun v g u f => by rw [mul_comm]; exact m u f v g)
  unfold n at *
  omega

end
end EPI.Incidence.Coble
