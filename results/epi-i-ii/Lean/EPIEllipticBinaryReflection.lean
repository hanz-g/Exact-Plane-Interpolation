import EPIEllipticBinaryRecovery

/-! A whole symmetric fibre sequence is determined by its entries at 0,…,n. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {u v : ℤ → LaurentSeries K} {c : ℤ → ℤ → LaurentSeries K}


structure Mirror (t n : ℕ) (f : ℤ → LaurentSeries K) : Prop where
  even : ∀ d, f (-d) = f d
  cross : ∀ d, f (d+n) = (parameter K).val ^ (4*(t:ℤ)*d) * f (d-n)

theorem Mirror.unique (a : Mirror t n u) (b : Mirror t n v) (q : 0 < n)
    (e : ∀ i : Fin (n+1), u i.val = v i.val) : u = v := by
  have r (f : ℤ → L₀) (h : Mirror t n f) (d : ℤ) : f d.natAbs = f d := by
    rcases le_total 0 d with j|j
    · rw [show (d.natAbs:ℤ) = d by omega]
    rw [show (d.natAbs:ℤ) = -d by omega,h.even]
  have h (k : ℕ) : u k = v k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases l : k ≤ n
      · exact e ⟨k,by omega⟩
      let d : ℤ := k-n
      have i := ih (d-n).natAbs (by dsimp [d];omega)
      rw [r u a,r v b] at i
      rw [show (k:ℤ)=d+n by dsimp [d];omega,a.cross,b.cross,i]
  ext d
  rw [← r u a d,← r v b d,h]

end
end EPI.Elliptic.Binary
