import EPIEllipticBinaryRamifiedLabels

/-! Extend a continuous substitution of the Laurent coefficient field to a ring embedding on any algebraic closure. Continuity on the closure is unnecessary. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK' laurentRank
open scoped Valued
local notation "L₀" => LaurentSeries K
variable {e : ℕ} (he : e ≠ 0)
open EPI.Incidence.Coble
open EPI.Incidence
variable {D : Coble.Div} (s : Torus K D)


theorem extend_field {U V W : Type*} [Field U] [Field V] [Field W]
    [Algebra U V] [Algebra.IsAlgebraic U V] [IsAlgClosed W] (f : U →+* W) :
    ∃ g : V →+* W, ∀ a, g (algebraMap U V a) = f a := by
  let _ := f.toAlgebra
  let g : V →ₐ[U] W := IsAlgClosed.lift
  exact ⟨g.toRingHom,g.commutes⟩

theorem extend_ramify (S : Type*) [Field S] [Algebra (LaurentSeries K) S]
    [Algebra.IsAlgebraic (LaurentSeries K) S] [IsAlgClosed S] :
    ∃ g : S →+* S, ∀ a, g (algebraMap L₀ S a) = algebraMap L₀ S (ramify he a) :=
  extend_field ((algebraMap L₀ S).comp (ramify he))

end
end EPI.Elliptic.Binary
