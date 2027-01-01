import EPIEllipticBinaryAdjugateGerm
import EPIEllipticBinaryAdjugateJets

/-! All the required vanishing is read before division. The second column only has to vanish at the mark. -/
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
variable [CharZero K]
variable {P : (LaurentSeries K)ˣ} {ξ : PowerSeries K}
    {U : Fin (n+1) → PowerSeries (LaurentSeries K)}
    {Y : PowerSeries (PowerSeries (LaurentSeries K))}
open Matrix
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {D : Coble.Div} {l : ℕ → ℤ} (s : Torus K D)


open scoped Classical

local notation "L₁" => PowerSeries L₀
local notation "L₂" => PowerSeries (PowerSeries L₀)


theorem adjugate_zero (t : Balanced n ((n:ℤ)-2*(numbers D).x) l) (p : 0 < n)
    (d : UnitTest s n l)
    (w : Reversal (numbers D).x (unitMap (includePS K) (s.rho n)) A)
    {B V : L₂} {δ : L₁} {b : ℕ → L₁}
    (o : constantCoeff (constantCoeff B) = 0)
    (e : δ ≠ 0) (u : δ ∣ X) (v : C X ∣ V)
    (f : ∀ j ≤ n, X^(j+(l j).toNat) ∣ b j)
    (a : C δ ^ n * unfolded s A =
      ∑ j ∈ Finset.range (n+1), V^(n-j) * B^j * C (b j)) :
    A = 0 :=
  reversal_zero s t p d w (adjugate_parameter t.gentle.stair o e u v f a)

end
end EPI.Elliptic.Binary
