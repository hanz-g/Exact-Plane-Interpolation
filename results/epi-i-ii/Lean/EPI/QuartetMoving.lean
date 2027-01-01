import EPI.QuartetMotion

/-! A family of independently moving quartets on the fixed central
row space. Kernel comparison uses the original scaled evaluation series. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision EPI.Matching LinearMap Filter
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)
  (r : ∀ i, Motion (q i)) (s : I → Scale K)

def moving := fun i => (r i).block (F i) (s i)
def raw := Many.raw C (moving q F r s)

def identify (U : Type*) [AddCommGroup U] [Module K U] :
    (U × (∀ i, Rows (r i).jets (q i).v.cutoff)) ≃ₗ[K] Output q U :=
  (LinearEquiv.refl K U).prodCongr (LinearEquiv.piCongrRight fun i => (r i).identify)

def aligned (d : ℕ) : V →ₗ[K] Output q U :=
  (identify q r U).toLinearMap.comp (Many.matrix C (moving q F r s) d)

theorem aligned_apply (d : ℕ) (x : V) :
    aligned C q F r s d x =
    ((if d = 0 then C else 0) x,fun i => (r i).identify (((r i).block (F i) (s i)).matrix d x)) :=
  rfl

theorem aligned_zero : aligned C q F r s 0 = T C q F 0 := by
  apply LinearMap.ext
  intro x
  rw [aligned_apply]
  have e : (fun i => (r i).identify (((r i).block (F i) (s i)).matrix 0 x)) =
      (fun i => ((q i).block (F i)).matrix 0 x) :=
    funext fun i => (r i).zero (F i) (s i) x
  rw [e]
  rfl

theorem aligned_linear (x : V) :
    aligned C q F r s 1 x = (0,fun i => (s i).speed • (r i).drift (F i) x) := by
  rw [aligned_apply,ite_eq_right one_ne_zero]
  exact Prod.ext rfl (funext fun i => (r i).linear (F i) (s i) x)

variable [Fintype I] [FiniteDimensional K V]
  (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]

theorem aligned_kernel :
    ker (genericMap L (raw C q F r s)) = ker (genericMap L (aligned C q F r s)) := by
  rw [raw,Many.kernel_eq]
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  exact (reindex_iff L (Many.matrix C (moving q F r s)) (identify q r U).toLinearMap
    (identify q r U).injective x)

theorem aligned_obstruction :
    finrank L (ker (genericMap L (raw C q F r s))) + firstRank (aligned C q F r s) ≤
      k C q F := by
  rw [aligned_kernel]
  have h := first_obstruction L (aligned C q F r s)
  rw [aligned_zero] at h
  exact h

end Cluster

end
end EPI.Quartet
