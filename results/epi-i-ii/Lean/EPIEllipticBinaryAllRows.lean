import EPIEllipticBinaryShiftPair

/-! The original translation without parity division, and the induced fibre equation. -/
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


theorem full_shift (s : (t:ℤ) = h*n) (a : Automorphic n h N (parameter K) R c)
    (v d : ℤ) :
    c (v+h) (d+n) = R.val * (parameter K).val ^ ((t:ℤ)*(2*d+2*(v+N))) * c v d := by
  rw [a.translate]
  by_cases e : Even (v+N-d)
  · have p : 2*((v+N+d)/2) = v+N+d := by rw [Int.even_iff] at e;omega
    rw [← zpow_mul,s,show 4*h*(n:ℤ)*((v+N+d)/2) = h*n*(2*d+2*(v+N)) by
      linear_combination 2*h*(n:ℤ)*p]
  rw [a.parity v d e,mul_zero,mul_zero]

theorem all_mirror (s : (t:ℤ) = h*n) (a : Automorphic n h N (parameter K) R c) (v : ℤ) :
    Mirror t n (c v) := by
  have y := of_slide (a.swap (v-h+h)) (a.swap (v-h)) (full_shift s a (v-h))
  rwa [sub_add_cancel] at y

def combine (t : ℕ) (w : Fin (n+1) → L₀) (d : ℤ) :=
  ∑ i, w i * includePS K (column K t n i d)

theorem combination (p : 0 < t) (w : Fin (n+1) → L₀) : Mirror t n (combine t w) := by
  refine ⟨fun d => packed_swap (A:=fun i _ => w i) p 0 d,?_⟩
  intro d
  rw [combine,combine,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have b := (column_mirror (K:=K) p i).cross d
  rw [b,mul_left_comm]

end
end EPI.Elliptic.Binary
