import EPIEllipticBinaryMarkedSquare

/-! An isomorphism on the space of univariate germs itself, independent of the Fourier parametrization. -/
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
variable {Z : Fin 2 → ℤ → LaurentSeries K}
open LinearMap Module
open scoped TensorProduct
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {D : Coble.Div} (s : Torus K D)
variable [CharZero K]
variable (p : 0 < n) (q : 0 < (n:ℤ)-2*(numbers D).x)

variable (c : RegularPeriod s n)

include p q in
theorem germ_bijective (c : RegularPeriod s n) :
    Function.Bijective (readJet (chartOrders D n) (baseSpan s S n).subtype) := by
  rw [marked_span p s q]
  let f := extendRows S (waveLinear q p (N:=(n:ℤ)-(numbers D).x) (by ring)
    (s.rho n) s.pointRoot)
  have h : Function.Bijective (readJet (chartOrders D n) f) := chart_square s p q c
  constructor
  · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ a
    apply Subtype.ext
    exact congrArg f (h.1 a)
  intro z
  obtain ⟨x,rfl⟩ := h.2 z
  exact ⟨⟨_,x,rfl⟩,rfl⟩

def chartEquiv (S : Type*) [Field S] [Algebra L₀ S] (p : 0 < n)
    (q : 0 < (n:ℤ)-2*(numbers D).x) (c : RegularPeriod s n) :
    ↥(baseSpan s S n) ≃ₗ[S] (Index n (chartOrders D n) → S) :=
  LinearEquiv.ofBijective _ (germ_bijective s p q c)

theorem chart_apply (x : baseSpan s S n) (i : Index n (chartOrders D n)) :
    chartEquiv s S p q c x i = coeff i.2.val (x.val i.1) := rfl

end
end EPI.Elliptic.Binary
