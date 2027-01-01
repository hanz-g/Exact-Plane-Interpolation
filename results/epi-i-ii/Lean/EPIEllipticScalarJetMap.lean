import EPIEllipticScalarArcFlag
import EPIEllipticJetCoefficients

/-! A finite system on independent scalar line sections. The same matrix of binomial coefficients is used in every jet order. -/
namespace EPI.Elliptic.Scalar
open Polynomial
set_option autoImplicit false
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} {s : PowerSeries K}
local notation "P₀" => PowerSeries K

open EPI.Incidence.Coble.TwoWeights
variable {u : ℕ → ℕ} {t c b : PowerSeries K}

open PowerSeries LinearMap
variable {V : Type*} [AddCommGroup V] [Module K V]


def translate (c : P₀) : Rows K n →ₗ[K] Rows K n where
  toFun x := shift 1 (-c) x
  map_add' := by
    intro x y
    funext i
    simp only [shift,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    funext i
    simp only [shift,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_mul_assoc]

def lengths (n : ℕ) (u : ℕ → ℕ) (i : ℕ) : ℤ := ↑(n-i+u i)

def jets (u : ℕ → ℕ) (c : P₀) (F : V →ₗ[K] Rows K n) :
    V →ₗ[K] (Index n (lengths n u) → K) := readJet (lengths n u) ((translate c).comp F)

theorem mem_jets (u : ℕ → ℕ) (c : P₀) (F : V →ₗ[K] Rows K n) (x : V) :
    x ∈ ker (jets u c F) ↔ test X c u (F x) := by
  rw [jets,mem_readJet]
  simp only [lengths,Int.ofNat_lt,test,PowerSeries.X_pow_dvd_iff]
  rfl

end
end EPI.Elliptic.Scalar
