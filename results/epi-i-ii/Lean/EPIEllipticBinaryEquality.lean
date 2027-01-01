import EPIEllipticChosenGenerators
import EPIEllipticBinaryTorusRows

/-! After any further scalar extension every finite row test may use one-variable waves in place of the ordered square. -/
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
variable [CharZero K]
variable {P : (LaurentSeries K)ˣ} {ξ : PowerSeries K}
    {U : Fin (n+1) → PowerSeries (LaurentSeries K)}
    {Y : PowerSeries (PowerSeries (LaurentSeries K))}
open Matrix
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {D : Coble.Div} {l : ℕ → ℤ} (s : Torus K D)
variable (J : Type*) [Field J] [Algebra (LaurentSeries K) J]


def scalarSpan (n : ℕ) : Submodule J (Rows J n) :=
  Submodule.span J (Set.range fun x : univariate s n => overRows J (binaryRows s x))

theorem span_eq (b : Balanced n ((n:ℤ)-2*(numbers D).x) l) (q : 0 < n) :
    scalarSpan s J n = s.germSpan J n := by
  change scalarSpan s J n = Submodule.span J
    (Set.range fun x : s.characters n => overRows J (s.taylor b q x))
  unfold scalarSpan
  apply congrArg (Submodule.span J)
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨asCharacters s b q x,congrArg (overRows J) (as_rows s b q x)⟩
  rintro ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := (asCharacters s b q).surjective x
  exact ⟨y,congrArg (overRows J) (as_rows s b q y).symm⟩

theorem samples_iff (b : Balanced n ((n:ℤ)-2*(numbers D).x) l) (q : 0 < n)
    (r : ℕ) (x : Rows J n) :
    s.MatchesTo J n r x ↔ ∃ y ∈ scalarSpan s J n, AgreeThrough r y x := by
  rw [span_eq s J b q]
  rfl

end
end EPI.Elliptic.Binary
