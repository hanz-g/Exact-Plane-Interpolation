import EPI.QuartetOddTest
import EPI.ScaledChart

/-! Comparison on the generic fiber with genuine, shifted Hasse jets
at the four moving labels in each block. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

theorem General.injective (g : General a b c d) : Function.Injective (sites a b c d) := by
  have ab := neq g.abc
  have ac := (neq (rotate (rotate g.abc))).symm
  have ad := (neq (rotate (rotate g.abd))).symm
  have bc := neq (rotate g.abc)
  have bd := neq (rotate g.abd)
  have cd := neq g.cda
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [sites,ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]

open EPI.Leading EPI.Collision EPI.Matching LinearMap Filter
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)
  (r : ∀ i, Motion (q i)) (s : I → Scale K)

def Motion.points {q : Cluster K} (r : Motion q) := sites r.a r.b r.c r.d

def unshifted :=
  stationary C (fun d => LinearMap.pi (fun i =>
    (s i).series (movingJet (F i) (q i).v.w (r i).points) d))

variable [Fintype I] [FiniteDimensional K V]
  (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]

theorem unshifted_kernel :
    ker (genericMap L (unshifted C q F r s)) = ker (genericMap L (raw C q F r s)) := by
  ext u
  rw [LinearMap.mem_ker,LinearMap.mem_ker,unshifted,raw,Many.raw]
  unfold stationary
  rw [product_zero,product_zero,rows_family_iff,rows_family_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  exact SetLike.ext_iff.mp (unshift_jets L (s i) (F i) (q i).v.w (r i).points).symm u

end Cluster

end
end EPI.Quartet
