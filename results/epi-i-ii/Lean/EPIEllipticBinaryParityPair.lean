import EPIEllipticBinaryPeriodEquivalence

/-! A single reflection pairs the allowed period coordinates with their complement, also when h=1. -/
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

def toggle (n : ℕ) (h : ℤ) : Equiv.Perm (Grid n h) :=
  if Even n then Equiv.prodCongr (Equiv.refl _) Fin.revPerm
  else Equiv.prodCongr Fin.revPerm (Equiv.refl _)

theorem toggle_allowed (e : 2*N = n+h) (p : Grid n h) :
    allowed N p ↔ ¬ allowed N (toggle n h p) := by
  rcases p with ⟨i,j⟩
  unfold toggle
  split
  · rename_i u
    rw [Nat.even_iff] at u
    simp only [allowed,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,Fin.revPerm_apply,Fin.val_rev,
      Int.even_iff]
    omega
  rename_i u
  rw [Nat.even_iff] at u
  simp only [allowed,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,Fin.revPerm_apply,Fin.val_rev,
    Int.even_iff]
  omega

theorem entry_card (e : 2*N = n+h) :
    2 * Fintype.card (Entry n h N) = (n+1)*h.toNat := by
  let f : Entry n h N ≃ {a : Grid n h // ¬ allowed N a} :=
    Equiv.subtypeEquiv (toggle n h) (toggle_allowed e)
  have a := Fintype.card_congr f
  rw [Fintype.card_subtype_compl] at a
  simp only [Grid,Entry,Fintype.card_prod,Fintype.card_fin] at a ⊢
  omega

end
end EPI.Elliptic.Binary
