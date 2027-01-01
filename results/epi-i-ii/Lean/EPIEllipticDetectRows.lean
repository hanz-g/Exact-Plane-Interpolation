import EPIEllipticJetCoefficients

/-! A single finite Taylor truncation detects a finite-dimensional space of row tuples. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries Module LinearMap
open scoped TensorProduct Classical
variable {S : Type*} [Field S] {L : Type*} [Field L] [Algebra S L]
    {V : Type*} [AddCommGroup V] [Module S V] {n : ℕ} {m : ℕ → ℤ}

def AgreeThrough (r : ℕ) (x y : Rows S n) : Prop :=
  ∀ i k, k < r → coeff k (x i) = coeff k (y i)

theorem detects_rows (W : Submodule S (Rows S n)) [FiniteDimensional S W] :
    ∃ r : ℕ, ∀ x y : Rows S n, x ∈ W → y ∈ W → AgreeThrough r x y → x = y := by
  let K (r : ℕ) := ker (readJet (fun _ => (r:ℤ)) W.subtype)
  have cut (x : W) (r : ℕ) :
      x ∈ K r ↔ ∀ i k, k < r → coeff k (x.val i) = 0 := by
    simp only [K,mem_readJet,Int.ofNat_lt,Submodule.subtype_apply]
  have anti : Antitone K := by
    intro i j h x a
    exact (cut x i).mpr fun t k y => (cut x j).mp a t k (y.trans_le h)
  have ex : ∃ m : ℕ, ∃ r, finrank S (K r) = m := ⟨_,0,rfl⟩
  obtain ⟨r,w⟩ := Nat.find_spec ex
  have stable (k : ℕ) (h : r ≤ k) : K k = K r :=
    Submodule.eq_of_le_of_finrank_le (anti h) (w.trans_le (Nat.find_min' ex ⟨k,rfl⟩))
  refine ⟨r,?_⟩
  intro x y a b g
  let v : W := ⟨x-y,W.sub_mem a b⟩
  have d : v ∈ K r := by
    apply (cut _ _).mpr
    intro i k t
    change coeff k (x i - y i) = 0
    rw [map_sub,g i k t,sub_self]
  apply sub_eq_zero.mp
  funext i
  ext k
  have e : v ∈ K (r+k+1) := by rw [stable _ (by omega)]; exact d
  exact ((cut _ _).mp e i k (by omega)).trans (map_zero (coeff k)).symm

end
end EPI.Elliptic
