import EPIEllipticBinaryStripOrders

/-! With odd h, opposite components use complementary parities of the same interval. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable [CharZero K]
variable (q : 0 < h) (p : 0 < n) (e : 2*N = n+h)
variable (L P : (PowerSeries K)ˣ)
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {l : ℕ → ℤ}
open LinearMap Module
open scoped TensorProduct

theorem strip_pair (e : 2*N = n+h) (b : Odd h) (i : Fin (n+1)) :
    (closedStrip h N i).card + (closedStrip h N i.rev).card = h.toNat := by
  let s := Finset.Icc (-(h/2)) (h/2)
  have w : closedStrip h N i.rev = s.filter (fun v => ¬ Even (v+N-i.val)) := by
    unfold closedStrip
    apply Finset.filter_congr
    intro v _
    rcases b with ⟨t,ht⟩
    rw [Fin.val_rev,Int.even_iff,Int.even_iff]
    omega
  unfold closedStrip at w ⊢
  rw [w,Finset.card_filter_add_card_filter_not]
  rw [Int.card_Icc]
  rcases b with ⟨t,ht⟩
  omega

theorem strip_card (e : 2*N = n+h) (b : Odd h) :
    2 * Fintype.card (Index n (stripOrders h N)) = (n+1)*h.toNat := by
  unfold Index
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp only [len,stripOrders,Int.toNat_natCast]
  rw [two_mul]
  let f : Fin (n+1) → ℕ := fun i => (closedStrip h N i).card
  calc
    _ = ∑ i : Fin (n+1), (f i + f i.rev) := by
      rw [Finset.sum_add_distrib]
      exact congrArg (fun z => (∑ i, f i) + z) (Equiv.sum_comp Fin.revPerm f).symm
    _ = _ := by
      simp only [f,strip_pair e b,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

end
end EPI.Elliptic.Binary
