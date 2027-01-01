import EPI.CobleEvaluate

/-! Choose points inductively so that two interpolation maps are both onto and each point detects a simple zero. No curve smoothness hypothesis is needed. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open Module
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T] {n : ℕ}
  {U V Y : Submodule K T} {E : Fin n → T →ₐ[K] K}

def SimpleAt (p : T →ₐ[K] K) (U : Submodule K T) :=
  ∃ δ : T →ₐ[K] D K, (∀ x, (δ x).fst = p x) ∧
    ∃ x ∈ U, p x = 0 ∧ (δ x).snd ≠ 0

def Rich (U : Submodule K T) :=
  ∀ x : T, x ≠ 0 → ∃ p : T →ₐ[K] K, p x ≠ 0 ∧ SimpleAt p U

theorem Rich.select [IsDomain T] (h : Rich U) (u : n ≤ finrank K U)
    (v : n ≤ finrank K V) :
    ∃ E : Fin n → T →ₐ[K] K, Onto E U ∧ Onto E V ∧ ∀ i, SimpleAt (E i) U := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,fun _ => ⟨0,Subsingleton.elim _ _⟩,
      fun _ => ⟨0,Subsingleton.elim _ _⟩,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨E,s,t,q⟩ := ih (by omega) (by omega)
    obtain ⟨x,a,b,c⟩ := vanish E (show n < finrank K U from u)
    obtain ⟨y,d,e,f⟩ := vanish E (show n < finrank K V from v)
    obtain ⟨p,j,r⟩ := h _ (mul_ne_zero b e)
    rw [map_mul,mul_ne_zero_iff] at j
    refine ⟨Fin.cons p E,s.cons a c j.1,t.cons d f j.2,?_⟩
    intro i
    cases i using Fin.cases
    · exact r
    simpa using q _

theorem deriv_product (p : T →ₐ[K] K) (δ : T →ₐ[K] D K)
    (a : ∀ t, (δ t).fst = p t) (x y : T) :
    (δ (x*y)).snd = p x * (δ y).snd + p y * (δ x).snd := by
  have b (t : T) : δ t = jet (p t) (δ t).snd := TrivSqZeroExt.ext (a t) rfl
  rw [map_mul,b x,b y,jet_mul,jet_snd]
  rfl

end
end EPI.Incidence.Coble
