import EPIEllipticBinaryRender

/-! The whole unfiltered space is the image of the base expansions after extension of scalars. -/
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
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {r u v : PowerSeries S}
variable {ξ : PowerSeries K}
variable {x y : Rows S n}
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {D : Coble.Div} {l : ℕ → ℤ} (s : Torus K D)


def baseSpan (s : Torus K D) (S : Type*) [Field S] [Algebra L₀ S] (n : ℕ) :
    Submodule S (Rows S n) :=
  Submodule.span S (Set.range fun a : univariate s n =>
    overRows S (wave ((n:ℤ)-(numbers D).x) s.root a.val))

variable [CharZero K]

theorem render_span (b : Balanced n ((n:ℤ)-2*(numbers D).x) l) (q : 0 < n) :
    (baseSpan s S n).map (render s.trace (step n ((n:ℤ)-2*(numbers D).x)) n) =
      s.germSpan S n := by
  rw [← span_eq s S b q,baseSpan,Submodule.map_span,← Set.range_comp,scalarSpan]
  simp only [Function.comp_def,render_map]
  rfl

end
end EPI.Elliptic.Binary
