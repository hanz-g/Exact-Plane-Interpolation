import EPIEllipticBinaryAlignment

/-! Finite-height matching is membership in a linear subspace of the original space of sections. -/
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

def overLinear (B S : Type*) [Field B] [Field S] [Algebra B S] (n : ℕ) :
    Rows B n →ₗ[B] Rows S n :=
  LinearMap.pi fun i => (PowerSeries.mapAlgHom (Algebra.ofId B S)).toLinearMap.comp
    (LinearMap.proj i)

def preimage (s : Torus K D) (d : ℕ) (a u v : PowerSeries S)
    (F : V →ₗ[B] Rows B n) : Submodule B V :=
  let l : ℕ → ℤ := fun _ => d
  let A := readJet l (alignRows a u v n)
  let R := LinearMap.range (readJet l (baseSpan s S n).subtype)
  (R.restrictScalars B).comap ((A.restrictScalars B).comp ((overLinear B S n).comp F))

theorem mem_preimage (F : V →ₗ[B] Rows B n) (x : V) :
    x ∈ preimage s d a u v F ↔
    ∃ y ∈ baseSpan s S n, Truncated d a u v (overRows S (F x)) y := by
  let l : ℕ → ℤ := fun _ => d
  change (∃ z : baseSpan s S n, readJet l (baseSpan s S n).subtype z =
    readJet l (alignRows a u v n) (overRows S (F x))) ↔ _
  constructor
  · rintro ⟨z,h⟩
    exact ⟨z.val,z.property,truncated_iff.mpr fun i j b =>
      congrFun h ⟨i,⟨j,Int.lt_toNat.mpr (Int.ofNat_lt.mpr b)⟩⟩⟩
  rintro ⟨y,h,z⟩
  refine ⟨⟨y,h⟩,?_⟩
  funext i
  exact truncated_iff.mp z i.1 i.2.val (Int.ofNat_lt.mp (Int.lt_toNat.mp i.2.isLt))

end
end EPI.Elliptic.Binary
