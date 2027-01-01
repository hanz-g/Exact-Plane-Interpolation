import EPIEllipticBinaryBaseJet

/-! Every output of the finite one-variable polynomial comparison matches the original theta germs. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {r u v : PowerSeries S}
variable {ξ : PowerSeries K}
variable {x y : Rows S n}
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {D : Coble.Div} {l : ℕ → ℤ} (s : Torus K D)


variable [CharZero K]

theorem original (b : Balanced n ((n:ℤ)-2*(numbers D).x) l) (q : 0 < n)
    {d : ℕ} (e : y ∈ baseSpan s S n) (m : Truncated d r u v x y) :
    s.MatchesTo S n d (pullFrame n (frameScale r s.trace (step n ((n:ℤ)-2*(numbers D).x)) n)
      (relative u v s.trace (step n ((n:ℤ)-2*(numbers D).x))) x) := by
  refine ⟨_,?_,jet_match (step_pos b q) m s.trace⟩
  rw [← render_span s b q]
  exact ⟨y,e,rfl⟩

end
end EPI.Elliptic.Binary
