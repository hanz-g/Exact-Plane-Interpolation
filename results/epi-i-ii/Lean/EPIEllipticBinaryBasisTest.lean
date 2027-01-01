import EPIEllipticBinaryJetImage

/-! The same two frame units need only work on a basis over the original ground field. -/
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
variable {Z : Fin 2 → ℤ → LaurentSeries K}
open LinearMap Module
open scoped TensorProduct
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {D : Coble.Div} (s : Torus K D)

variable (p : 0 < n) (q : 0 < (n:ℤ)-2*(numbers D).x)

variable (c : RegularPeriod s n)

variable {a u v : PowerSeries S} {x y : Rows S n} {d : ℕ}

variable {B V : Type*} [Field B] [Algebra B S] [AddCommGroup V] [Module B V]

variable [CharZero K]

theorem suffix_basis (F : V →ₗ[B] Rows B n)
    (l : ((n:ℤ)+1)/2-(numbers D).x ≤ d)
    {ι : Type*} (E : Module.Basis ι B V) :
    (∀ x, Suffix s p q c d (aligned a u v (overRows S (F x)))) ↔
      ∀ i, Suffix s p q c d (aligned a u v (overRows S (F (E i)))) := by
  refine ⟨fun h i => h _,fun h x => ?_⟩
  have r (y : V) : y ∈ preimage s d a u v F ↔
      Suffix s p q c d (aligned a u v (overRows S (F y))) :=
    (mem_preimage s F y).trans (suffix_iff s p q c l)
  have w : Submodule.span B (Set.range E) ≤ preimage s d a u v F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (r _).mpr (h i)
  rw [E.span_eq] at w
  exact (r x).mp (w trivial)

end
end EPI.Elliptic.Binary
