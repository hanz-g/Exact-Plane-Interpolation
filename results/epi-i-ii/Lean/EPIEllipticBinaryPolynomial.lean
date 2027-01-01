import EPIEllipticBinaryBaseSpan

/-! The comparison of binary coefficients is a polynomial identity over a single truncated base ring. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
local notation "B₀" => PowerSeries S
local notation "B₁" => PowerSeries (PowerSeries S)
variable {r u v : PowerSeries S}
variable {ξ : PowerSeries K}
variable {x y : Rows S n}


def plain (y : Rows S n) : Polynomial B₀ :=
  ∑ i, Polynomial.C (y i) * Polynomial.X ^ i.val

def aligned (r u v : B₀) (x : Rows S n) : Polynomial B₀ :=
  Polynomial.C r * ∑ j ∈ Finset.range (n+1),
    (Polynomial.C u + Polynomial.C v * Polynomial.X)^j * Polynomial.C (fromTop x j)

def put (a : B₁) : Polynomial B₀ →+* B₁ := Polynomial.eval₂RingHom C a

theorem put_C (a : B₁) (c : B₀) : put a (Polynomial.C c) = C c :=
  Polynomial.eval₂_C _ _

theorem put_X (a : B₁) : put a Polynomial.X = a :=
  Polynomial.eval₂_X _ _

theorem scaled (r u v : B₀) (x : Rows S n) (ξ : P₀) (t : ℕ) :
    liftTo S (theta ξ t 0) ^ n * put (liftTo S (ratio ξ t)) (aligned r u v x) =
    evaluateFrame (frameScale r ξ t n) (relative u v ξ t) n (fromTop x) := by
  simp only [aligned,map_mul,put_C,map_sum,map_pow,map_add,put_X,frameScale,relative,evaluateFrame]
  rw [← mul_assoc,mul_comm _ (C r)]

end
end EPI.Elliptic.Binary
