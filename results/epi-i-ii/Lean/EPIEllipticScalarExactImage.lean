import EPIEllipticScalarTwoProjections

/-! The scalar equations characterize the full local image, including all the requested vanishing orders. -/
namespace EPI.Elliptic.Scalar
open Polynomial
set_option autoImplicit false
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} {s : PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "R₀" => Polynomial (PowerSeries K)


theorem recover {p : R₀} (d : p.natDegree ≤ n) :
    binary (n:=n) (fun i => p.coeff i.val) = p := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  by_cases h : k < n+1
  · exact coeff_binary (n:=n) (K:=K) (fun i => p.coeff i.val) ⟨k,h⟩
  rw [coeff_eq_zero_of_natDegree_lt ((degree_binary (n:=n) (K:=K) (fun i => p.coeff i.val)).trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt (d.trans_lt (by omega))]

theorem project_injective {t : P₀} (u : t ≠ 0) (c : P₀) :
    Function.Injective (project (n:=n) t c) := by
  intro x y a
  funext i
  apply mul_left_cancel₀ (pow_ne_zero (n-i.val) u)
  rw [← undo_project t c x,← undo_project t c y,a]

def flag (t : P₀) (u : Fin (n+1) → ℕ) (x : Coords K n) :=
  ∀ i, t^(u i) ∣ x i

def scalarJets (t c : P₀) (u : Fin (n+1) → ℕ) (p : R₀) :=
  ∀ i, t^(n-i.val+u i) ∣ (taylor (-c) p).coeff i.val

theorem image_iff {t : P₀} (z : t ≠ 0) (c : P₀) (u : Fin (n+1) → ℕ)
    {p : R₀} (d : p.natDegree ≤ n) :
    scalarJets t c u p ↔ ∃! x : Coords K n, flag t u x ∧ project t c x = p := by
  constructor
  · intro h
    have f (i : Fin (n+1)) := h i
    simp only [pow_add] at f
    choose a w using f
    let x : Coords K n := fun i => t^(u i) * a i
    have e : project t c x = p := by
      have l : powerScale t x = fun i => (taylor (-c) p).coeff i.val := by
        funext i
        rw [w i,mul_assoc]
        rfl
      rw [project,l,recover (by rwa [natDegree_taylor]),taylor_taylor,add_neg_cancel,taylor_zero]
    exact ⟨x,⟨fun i => ⟨a i,rfl⟩,e⟩,fun y a => project_injective z c (a.2.trans e.symm)⟩
  rintro ⟨x,⟨l,rfl⟩,_⟩ i
  rw [pow_add,undo_project]
  exact mul_dvd_mul_left _ (l i)

end
end EPI.Elliptic.Scalar
