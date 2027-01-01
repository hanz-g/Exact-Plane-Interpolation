import EPIEllipticBinaryParameterSuffix

/-! A scalar extension followed by a formal base change preserves the basis-wise criterion. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ}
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

variable {δ δ' : PowerSeries S}

variable [CharZero K]

theorem coordinate_basis (e : PowerSeries S ≃ₐ[S] PowerSeries S) (F : V →ₗ[B] Rows B n)
    (l : ((n:ℤ)+1)/2-(numbers D).x ≤ d)
    {ι : Type*} (E : Module.Basis ι B V) :
    (∀ x, Suffix s p q c d (aligned a u v (reframe δ n (changeParameter e n (overRows S (F x)))))) ↔
      ∀ i, Suffix s p q c d (aligned a u v (reframe δ n (changeParameter e n (overRows S (F (E i)))))) := by
  refine ⟨fun h i => h _,fun h x => ?_⟩
  let T : V →ₗ[B] Rows S n :=
    (((reframe δ n).comp (changeParameter e n)).restrictScalars B).comp ((overLinear B S n).comp F)
  let R := preimage s d a u v (LinearMap.id (M:=Rows S n) (R:=S))
  have r (y : V) : y ∈ (R.restrictScalars B).comap T ↔
      Suffix s p q c d (aligned a u v (reframe δ n (changeParameter e n (overRows S (F y))))) := by
    change T y ∈ R ↔ _
    have e : overRows S ((LinearMap.id (M:=Rows S n) (R:=S)) (T y)) = T y := by
      funext i
      simp only [overRows,LinearMap.id_apply,Algebra.algebraMap_self,PowerSeries.map_id,id_eq]
    unfold R
    rw [mem_preimage,e]
    exact suffix_iff s p q c l
  have w : Submodule.span B (Set.range E) ≤ (R.restrictScalars B).comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (r _).mpr (h i)
  rw [E.span_eq] at w
  exact (r x).mp (w trivial)

end
end EPI.Elliptic.Binary
