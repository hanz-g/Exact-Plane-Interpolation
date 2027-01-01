import EPIEllipticBinaryScalarVanishing
import EPIEllipticTateLineRowByRow
import EPIEllipticSlowInterval

/-! Both scalar tests on the full real interval. Arbitrary higher coefficients and independent choices of ramification and labels are allowed in the two degrees. -/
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
variable [CharZero K]
variable {P : (LaurentSeries K)ˣ} {ξ : PowerSeries K}
    {U : Fin (n+1) → PowerSeries (LaurentSeries K)}
    {Y : PowerSeries (PowerSeries (LaurentSeries K))}
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {D : Coble.Div} {l : ℕ → ℤ} (s : Torus K D)


open scoped Classical


open EPI.Elliptic.TateLine (Germ Centre BinaryKernel ScalarKernel)
open EPI.Elliptic.Homogeneous (form)
variable {u : P₀ˣ}

variable {z m₀ : ℝ} {a₀ : ℤ}
open EPI.Elliptic


def Vanishing (s : Torus K D) (n : ℕ) (l : ℕ → ℤ) :=
  ScalarKernel (scalarPeriod K D n) (s.root^2) (scalarFactor s n) n (scalarDegree D n) l

theorem both_scalar (r : RangeData D m₀ a₀ (n+1) z) (f : FullInterval D m₀)
    (u v : Torus K D) :
    Vanishing u n (lower a₀ (numbers D).x n z) ∧
    Vanishing v (n+1) (higher a₀ (numbers D).x n z) := by
  have e := (r.powers f.1).2
  have p : 0 < n := by omega
  have w := f.2 _ _ _ r
  have s := r.profile.squares
  constructor
  · exact scalar_vanish u s.small p (w.units r.profile p (u.data n)).1
  apply scalar_vanish v _ (by omega)
  · simpa only [large,UnitTest,Torus.data,Nat.cast_add_one] using (w.units r.profile p (v.data n)).2
  · simpa only [Nat.cast_add_one] using s.large

theorem simultaneous {K' : Type*} [Field K'] [CharZero K'] :
    ConeEventually (fun D m => ∀ (a : ℤ) (n : ℕ) (z : ℝ), RangeData D m a (n+1) z →
      ∀ u v : Torus K' D, Vanishing u n (lower a (numbers D).x n z) ∧
        Vanishing v (n+1) (higher a (numbers D).x n z)) EPI.Tail.r (fun _ => 1) := by
  obtain ⟨ε,l,M,m,r⟩ := full_interval
  exact ⟨ε,l,M,m,fun D x hx w _ _ _ t u v => both_scalar t (r D x hx w) u v⟩

end
end EPI.Elliptic.Binary
