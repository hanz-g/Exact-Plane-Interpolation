import EPIEllipticBinaryFold

/-! Every inner Taylor sum is the corresponding coefficient of a binary form in two fixed theta functions. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable [CharZero K]


def theta (ξ : P₀) (t : ℕ) (a : ℤ) := onFibre ξ (atom K t a)

def basisTerm (ξ : P₀) (t : ℕ) (i : Fin (n+1)) : PowerSeries L₀ :=
  theta ξ t 0 ^ i.rev.val * theta ξ t 1 ^ i.val

theorem basis_sum (ξ : P₀) (p : 0 < t) (i : Fin (n+1)) (j : ℕ) :
    HasSum (fun d : ℕ => includePS K (column K t n i d) * jet (includePS K ξ) d j)
      (coeff j (basisTerm ξ t i)) := by
  have e := fibre_coeff_sum ξ (paired p i).decay (paired p i).even j
  simp only [onFibre,column_eval _ p,map_mul,map_pow] at e
  exact e

theorem row_sum (ξ : P₀) (p : 0 < t) (A : Fin (n+1) → ℤ → L₀) (v : ℤ) (j : ℕ) :
    HasSum (fun d : ℕ => pack t A v d * jet (includePS K ξ) d j)
      (∑ i, A i v * coeff j (basisTerm ξ t i)) := by
  have e := hasSum_sum (s:=Finset.univ) (fun i _ => (basis_sum ξ p i j).mul_left (A i v))
  apply e.congr_fun
  intro d
  simp only [pack,Finset.sum_mul,mul_assoc]

end
end EPI.Elliptic.Binary
