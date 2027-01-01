import EPIEllipticRegroupModes

/-! Raw grouped jets on the ordered square. Nonzero row factors are the only difference from the matrix. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {t : ℕ} {k : ℕ}

open PowerSeries
variable {L : (PowerSeries K)ˣ} {ξ : PowerSeries K}

open scoped PowerSeries.WithPiTopology
variable {S : Type*} [Field S] {f : PowerSeries K →+* S} {P R T : Sˣ}
variable {a c : ℤ → ℤ → S} {i : Index n l}

def rawRow (N : ℤ) (P : Sˣ) (ξ : S) (c : ℤ → ℤ → S)
    (j k : ℕ) (y : ℤ × ℕ) : S :=
  P.val ^ (y.1+N) * c y.1 y.2 * (jet ξ y.2 j * (y.1:S)^k)

def rowFactor (n : ℕ) (h N : ℤ) (l : ℕ → ℤ) (T : Sˣ) (j : ℕ) :=
  T.val ^ (h*n*weight N l j)

theorem weighted_scale (n : ℕ) (h N : ℤ) (l : ℕ → ℤ) (T P : Sˣ) (ξ : S)
    (c : ℤ → ℤ → S) (j k : ℕ) (y : ℤ × ℕ) :
    weighted n h N l T ξ (scale n h N T P c) j k y =
    rowFactor n h N l T j * rawRow N P ξ c j k y := by
  have e : energy n h N l y.1 y.2 j + -cost n h y.1 y.2 = h*n*weight N l j := by
    unfold energy fibreEnergy cost
    ring
  simp only [weighted,scale,LinearMap.coe_mk,AddHom.coe_mk,rawRow,rowFactor]
  rw [← e,zpow_add₀ T.ne_zero]
  ring

def record (n : ℕ) (h N : ℤ) (l : ℕ → ℤ) (T P : Sˣ) :=
  (asColumn n h N l T).comp (scale n h N T P)

variable [TopologicalSpace K] [TopologicalSpace S] [IsTopologicalRing S] {r : ℕ → ℤ}

theorem raw_sum (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n) (hf : Continuous f)
    (t : f X = T.val) (w : unitMap f L = R*P^h) (g : Automorphic n h N T R c)
    (ξ : PowerSeries K) (y : Index n r) :
    HasSum (rawRow N P (f ξ) c y.1 y.2.val)
      ((rowFactor n h N l T y.1)⁻¹ *
        table n h N l r L ξ f (record n h N l T P c) y) := by
  have z := g.scaled p P
  rw [← w] at z
  have s := weighted_sum b p m hf t z ξ (Nat.le_of_lt_succ y.1.isLt) y.2.val
  have e : rowFactor n h N l T y.1 ≠ 0 := zpow_ne_zero _ T.ne_zero
  exact (s.mul_left (rowFactor n h N l T y.1)⁻¹).congr_fun fun i => by
    rw [weighted_scale,inv_mul_cancel_left₀ e]

end
end EPI.Elliptic
