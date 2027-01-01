import EPIEllipticTotals

/-! Both square profiles from the signs alone, even for speed 1/2, with every run of length at most two. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n i j : ℕ} {h x : ℤ} {m l : ℕ → ℤ}
variable {a : ℤ} {z : ℝ}

structure Tests (a x : ℤ) (n : ℕ) (z : ℝ) : Prop where
  nonneg : 0 ≤ z
  speed : z ≤ 1/2
  gap : ((n:ℝ)+1)*z < a-1
  low : 0 ≤ loss a x (n+1) z
  high : loss a x (n+1) z ≤ (n+1:ℤ)-a-x

def lower (a x : ℤ) (n : ℕ) (z : ℝ) :=
  adjust n (n-2*x) (rows a z 1)

def higher (a x : ℤ) (n : ℕ) (z : ℝ) :=
  adjust (n+1) (n+1-2*x) (rows a z 0)

structure SquarePair (a x : ℤ) (n : ℕ) (z : ℝ) : Prop where
  small : Balanced n (n-2*x) (lower a x n z)
  large : Balanced (n+1) (n+1-2*x) (higher a x n z)
  drop : ∀ i ≤ n, lower a x n z i ≤ rows a z 1 i
  add : ∀ i ≤ n+1, rows a z 0 i ≤ higher a x n z i
  removed : amount n (rows a z 1) - amount n (lower a x n z) = loss a x (n+1) z
  extra : amount (n+1) (higher a x n z) - amount (n+1) (rows a z 0) =
    (n+1:ℤ)-a-x-loss a x (n+1) z

theorem Tests.squares (t : Tests a x n z) : SquarePair a x n z := by
  have p := rows_large (o:=1) (n:=n) t.nonneg (by simpa [add_comm] using t.gap)
  have q := rows_large (o:=0) (n:=n+1) t.nonneg (by simpa using t.gap)
  obtain ⟨e,f⟩ := signs a x n z
  have j := t.low
  have k := t.high
  have d : (n+1:ℤ)*(n-2*x) ≤ 2 * amount n (rows a z 1) := by omega
  have u : 2 * amount (n+1) (rows a z 0) ≤ ((↑(n+1:ℕ):ℤ)+1)*(n+1-2*x) := by
    rw [Nat.cast_add,Nat.cast_one,show (n:ℤ)+1+1=n+2 by ring]
    omega
  have b := (rows_narrow _ _ _ _).below u 0 (by omega)
  unfold pairRows at b
  have r : 3 ≤ (n:ℤ)-2*x := by
    have := q 0 (by omega)
    have := q (n+1-0) (by omega)
    omega
  have lo : Balanced n (n-2*x) (lower a x n z) :=
    balance (rows_gentle t.nonneg t.speed _ _ _) (fun i h => by linarith [p i h]) rfl (by omega)
  have hi : Balanced (n+1) (n+1-2*x) (higher a x n z) :=
    balance (rows_gentle t.nonneg t.speed _ _ _) (fun i h => by linarith [q i h])
      (x:=x) (by push_cast; rfl) (by omega)
  refine ⟨lo,hi,reduce (rows_narrow _ _ _ _) d,enlarge (rows_narrow _ _ _ _) u,?_,?_⟩
  · have := lo.sum
    omega
  · have v := hi.sum
    push_cast at v
    linarith

end
end EPI.Elliptic
