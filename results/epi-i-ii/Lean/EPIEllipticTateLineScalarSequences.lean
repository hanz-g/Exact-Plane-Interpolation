import EPIEllipticTateLineMoments

/-! Formulation using just the field, its topology, and the integer recursion. This lets the Laurent-series model retain its original valuation topology. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open PowerSeries Homogeneous
variable {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    {q a b c p : Kˣ} {d n N : ℕ} {s : ℕ → ℤ}
local notation "P₀" => PowerSeries K
local notation "P₁" => PowerSeries (PowerSeries K)
variable {x y : P₁} {A W : Fin (n+1) → ℤ → K}
    {T V : Fin (n+1) → P₀}


def Germ (p : Kˣ) (m : ℤ) (A : ℤ → K) (T : P₀) : Prop :=
  ∀ k : ℕ, HasSum (fun j : ℤ => coeff k (waveExp K (m*j)) * (A j * ↑(p^j))) (coeff k T)

def ScalarSection (q p c : Kˣ) (N : ℕ) (A : ℤ → K) (T : P₀) :=
  (∀ j : ℤ, A (j+N) = ↑(c*q^j) * A j) ∧ Germ p 2 A T

def ScalarKernel (q p a : Kˣ) (n N : ℕ) (s : ℕ → ℤ) : Prop :=
  ∀ (W : Fin (n+1) → ℤ → K) (T : Fin (n+1) → P₀),
    (∀ i, ScalarSection q p (a⁻¹*p^i.val) N (W i) (T i)) →
    Scalar.test X 1 (fun i => (s (n-i)).toNat) T → W = 0

def Centre (q p : Kˣ) (x y : P₁) : Prop :=
  ∃ L R : K,
    HasSum (fun j : ℤ => (q:K)^(j*(j-1)) * (p:K)^j) L ∧
    HasSum (fun j : ℤ => (q:K)^(j*j) * (p:K)^j) R ∧
    L * constantCoeff (constantCoeff x) + R * constantCoeff (constantCoeff y) = 0

def BinaryKernel (q p r : Kˣ) (n : ℕ) (k : ℤ) (s : ℕ → ℤ) (x y : P₁) : Prop :=
  ∀ (A : Fin (n+1) → ℤ → K) (V : Fin (n+1) → P₀),
    (∀ i j, A i.rev (j+(i.val:ℤ)-k) = (-1:K)^n * (r:K) * (q:K)^j * A i j) →
    (∀ i, Germ p 2 (A i) (V i)) →
    FlatJet n s (fun i => coeff i (form C V x y)) → A = 0

end
end EPI.Elliptic.TateLine
