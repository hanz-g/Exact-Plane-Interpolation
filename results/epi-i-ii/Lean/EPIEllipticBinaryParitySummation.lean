import EPIEllipticTateLineScalarSequences
import EPIEllipticBinaryAdjugateGerm
import EPIEllipticBinaryDistinguished

/-! Summing a family on its single parity class. The zero extension costs no convergence assumption. -/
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
variable {P : (LaurentSeries K)ˣ} {ξ : PowerSeries K}
    {U : Fin (n+1) → PowerSeries (LaurentSeries K)}
    {Y : PowerSeries (PowerSeries (LaurentSeries K))}
open Matrix
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {D : Coble.Div} {l : ℕ → ℤ} (s : Torus K D)


open scoped Classical


open EPI.Elliptic.TateLine (Germ Centre BinaryKernel ScalarKernel)
open EPI.Elliptic.Homogeneous (form)
variable {u : P₀ˣ}


omit [CharZero K] in
theorem stride {w : ℤ → L₀} {r : L₀} (e : ℤ)
    (h : ∀ j, ¬ Even (j-e) → w j = 0) :
    HasSum (fun j => w (2*j+e)) r ↔ HasSum w r := by
  have hi : Function.Injective (fun j : ℤ => 2*j+e) := by
    intro j k a
    dsimp only at a
    omega
  exact hi.hasSum_iff (fun j a => h j (fun x =>
    a ⟨(j-e)/2,by rw [Int.even_iff] at x;dsimp;omega⟩))

def nome (K : Type*) [Field K] (t : ℕ) : (LaurentSeries K)ˣ :=
  parameter K ^ (4*(t:ℤ))

theorem theta_parity (u : P₀ˣ) (v : 0 < t) (e : ℤ) (he : Even (e-a)) :
    HasSum (fun j : ℤ => (point u).val ^ (2*j+e) *
      (parameter K).val ^ ((t:ℤ)*(2*j+e)^2)) (constantCoeff (theta (traceAt u) t a)) := by
  have h : ∀ j, ¬ Even (j-e) → (point u).val^j * includePS K (atom K t a j) = 0 := by
    intro j x
    have k : ¬ Even (j-a) := by simp only [Int.even_iff] at x he ⊢;omega
    rw [atom,ite_eq_right k,map_zero,mul_zero]
  apply ((stride e h).mpr (theta_at u v a)).congr_fun
  intro j
  have k : Even (2*j+e-a) := by simp only [Int.even_iff] at he ⊢;omega
  rw [atom,ite_eq_left k,gaussian]

end
end EPI.Elliptic.Binary
