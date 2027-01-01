import EPIPaperIMovingZeroSplit

/-! A degree-seven wedge with a fixed triple zero rules out at most five parameters of any affine chart of a base-point-free pencil. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]

theorem support_card (S : Finset X) (m : X → ℕ) {P : X} (p : P ∈ S)
    (pos : ∀ x ∈ S, 0 < m x) :
    S.card + m P ≤ ∑ x ∈ S, m x + 1 := by
  classical
  have u : (S.erase P).card ≤ ∑ x ∈ S.erase P, m x := by
    simpa using (Finset.sum_le_sum (s:=S.erase P) (f:=fun _ => 1) (g:=m)
      (fun x h => pos x (Finset.mem_of_mem_erase h)))
  have c := Finset.sum_erase_add S m p
  have l := Finset.card_erase_add_one p
  omega

theorem five {E : X → V →ₗ[K] Plane K} {v w : V} (S : Finset X) (m : X → ℕ)
    {P : X} (p : P ∈ S) (pos : ∀ x ∈ S, 0 < m x)
    (degree : ∑ x ∈ S, m x ≤ 7) (triple : 3 ≤ m P)
    (base : ∀ x, E x v ≠ 0 ∨ E x w ≠ 0)
    (zeros : ∀ x, wedge (E x v) (E x w) = 0 → x ∈ S) :
    ∃ B : Finset K, B.card ≤ 5 ∧ ∀ t ∉ B, Nowhere E (v+t • w) := by
  obtain ⟨B,hb,h⟩ := count_pencil S base zeros
  have h0 := support_card S m p pos
  exact ⟨B,by omega,h⟩

end
end EPI.MovingZero
