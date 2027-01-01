import EPIEllipticBinaryEdgeInitial

/-! At even height a nonresonant period gives full rank at exactly half the height. -/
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
local notation "L₁" => PowerSeries (LaurentSeries K)
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable {L P : (PowerSeries K)ˣ} {i : Fin (n+1)} {v : ℤ}
variable {k : ℕ} {u : ℤ → K}

theorem exact_half [CharZero K] (q : 0 < m) (p : 0 < n) (e : 2*N = n+2*m)
    (a : Base (2*m) N (point L) A) {U : Fin (n+1) → L₁} (g : Expansion N (point P) A U)
    (c : constantCoeff (period (2*m) L P).val ^ 2 ≠ 1)
    (z : ∀ i k, k < m → coeff k (U i) = 0) : A = 0 := by
  by_contra ne
  have h : 0 < 2*(m:ℤ) := by omega
  obtain ⟨r,⟨i,v,b,t⟩,w⟩ := a.minimum h e ne
  have zero := tied_zero e (fun j => g.silent r j (z j))
    (fun _ _ => a.leading_support h p w) (a.initial_boundary P w) c
  obtain ⟨nz,l⟩ := order_at b P N
  have x := HahnSeries.leadingCoeff_ne_zero.mpr nz
  rw [HahnSeries.leadingCoeff_eq,l,t] at x
  exact x (zero i v)

end
end EPI.Elliptic.Binary
