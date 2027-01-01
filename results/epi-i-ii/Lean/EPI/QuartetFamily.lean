import EPI.CollisionMany

/-! A simultaneous family of quartets and unscaled singleton equations, with the local symbol of every center and the exact index of the common matrix. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Collision EPI.Leading LinearMap

structure Cluster (K : Type*) [Field K] where
  v : Diagram
  a : K × K
  b : K × K
  c : K × K
  d : K × K
  general : General a b c d
  pace : Scale K

namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

def jets (q : Cluster K) := layerAt q.v.w (sites q.a q.b q.c q.d)
def allowed (q : Cluster K) := q.v.target q.a q.b q.c q.d

def block (q : Cluster K) (F : ∀ j, V →ₗ[K] Layer K j) : Center K V (Targets K q.v.w) where
  outer := F
  jets := q.jets
  cut := q.v.cutoff
  full := q.v.complete q.general _ le_rfl
  basis := EPI.Collision.split q.jets
  scale := q.pace

theorem equations (q : Cluster K) (F : ∀ j, V →ₗ[K] Layer K j) (x : V) :
    (∀ j < q.v.cutoff, F j x ∈ symbolKernel q.jets j) ↔
      ∀ j, form K j (F j x) ∈ q.allowed j :=
  (normalized_kernel F q.jets q.v.cutoff x).symm.trans
    (q.v.central_all F q.general _ le_rfl x)

variable (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)

def blocks := fun i => (q i).block (F i)
def T := Many.matrix C (blocks q F)
def original := Many.raw C (blocks q F)
abbrev Output (U : Type*) := U × (∀ i, Rows (q i).jets (q i).v.cutoff)

theorem central (x : V) :
    x ∈ ker (T C q F 0) ↔ C x = 0 ∧ ∀ i j, form K j (F i j x) ∈ (q i).allowed j := by
  rw [T,Many.central]
  exact and_congr_right fun _ => forall_congr' fun i => (q i).equations (F i) x

theorem derivative (x : V) :
    T C q F 1 x = (0,fun i => (q i).pace.speed •
      (EPI.Collision.split (q i).jets).reduced (F i) (q i).v.cutoff 1 x) :=
  Many.linear C (blocks q F) x

variable [Fintype I] [FiniteDimensional K V]

theorem obstruction (L : Type*) [Field L] [Algebra (PowerSeries K) L]
    [IsFractionRing (PowerSeries K) L] :
    finrank L (ker (genericMap L (original C q F))) + firstRank (T C q F)
      ≤ finrank K (ker (T C q F 0)) :=
  Many.obstruction C (blocks q F) L

variable [FiniteDimensional K U]

theorem dimension :
    finrank K (ker (T C q F 0)) + (finrank K U + ∑ i, jetLength (q i).v.w) =
    finrank K V + finrank K (Output q U ⧸ range (T C q F 0)) := by
  have e := Many.index C (blocks q F)
  simp_rw [target_dimension] at e
  exact e

end Cluster

end
end EPI.Quartet
