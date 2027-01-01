import EPIEllipticTateLinePencilRank

/-! For a fixed power only three linear systems need to be compared. Inverse multipliers are written in the coefficient convention. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise
open ProductTest
variable (S : Type*) [Field S] [Algebra K S] {r : ℕ}
variable {x N : ℕ} {B : ℕ → ℕ → Submodule S (JetRing S r)}

def quadraticLines (r : ℕ) (q p : Kˣ) (j : ℕ) :=
  slice S r (germs q p ((-p⁻¹)^2*p^j) 2)

def residualLines (r : ℕ) (q p c : Kˣ) (d i : ℕ) :=
  slice S r (germs q p (c*(-p⁻¹)^d*p^i) d)

include hq

theorem quadratic_step (p c : Kˣ) (j i : ℕ) (h : 3 ≤ d) :
    quadraticLines S r q p j * residualLines S r q p c d i =
      residualLines S r q p c (d+2) (i+j) := by
  unfold quadraticLines residualLines
  rw [slice_pencil hq S h,pow_add,pow_add]
  congr 2
  ac_rfl

theorem three_systems (p c : Kˣ) (h : 3 ≤ N) (lt : N+4 < r)
    (rank : ∀ d i, 3 ≤ d → d ≤ N+2 → i ≤ x+d → finrank S (B d i) = d)
    (mul : ∀ j d i, j ≤ 1 → 3 ≤ d → d+2 ≤ N+2 → i ≤ x+d →
      quadraticLines S r q p j * B d i ≤ B (d+2) (i+j))
    (e : B (initial N) 0 ≤ residualLines S r q p c (initial N) 0)
    {i : ℕ} (k : i ≤ x+N) : B N i = residualLines S r q p c N i := by
  have a : ArrayData x N (quadraticLines S r q p) (residualLines S r q p c) B := by
    refine ⟨?_,rank,?_,mul,?_⟩
    · intro d i u v
      exact slice_theta hq S (by omega) (by omega) _ _
    · intro j d i _ g
      exact quadratic_step hq S p c j i g
    exact slice_unit hq S (by omega) _ _
  exact a.seed h e k

end
end EPI.Elliptic.TateLine
