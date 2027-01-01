import EPIPaperICommonNefSupportingZero

/-! On an open patch of nef unit vectors the only possible null integral classes lie on the very ray, including degree zero. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)

variable {w : Ten → ℝ} {U : Set (Ten → ℝ)}
open EPI.Ten.Nagata EPI.Quartet.Asymptotic
variable {b : Ten → ℕ} {d : ℕ}


theorem contact (h : sphereOpen U) (a : w ∈ U)
    (p : ∀ y ∈ U, Coble.Nef v (1:ℝ) y) {A : Div} (q : Effective v A)
    (e : pairing 1 w A = 0) :
    (fun j => (A.2 j:ℝ)) = (A.1:ℝ) • w := by
  apply supporting_nonnegative h a (by exact_mod_cast q.1)
  · rw [pairing,one_mul,sub_eq_zero] at e
    exact e.symm
  intro y l
  simpa only [pairing,one_mul,sub_nonneg] using p y l q

theorem strict_iff (h : sphereOpen U) (a : w ∈ U)
    (p : ∀ y ∈ U, Coble.Nef v (1:ℝ) y) :
    StrictlyNef v 1 w ↔ NoParallel v w := by
  refine ⟨strict_excludes_parallel ((sphere_equiv _).mp (h.1 a).2),?_⟩
  intro r A q n
  refine lt_of_le_of_ne (p w a q) fun e => ?_
  have l := contact h a p q e.symm
  have u : 0 < A.1 := by
    refine q.1.lt_of_ne fun t => n (Prod.ext t.symm (funext fun j => ?_))
    have z := congrFun l j
    rw [← t,Int.cast_zero,zero_smul,Pi.zero_apply] at z
    exact_mod_cast z
  have k : realOrders (ordersOf A) = (A.1.toNat:ℝ) • w := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg q.1,← l]
    funext j
    have y : 0 ≤ A.2 j := by
      have z : 0 ≤ (A.2 j:ℝ) :=
        (congrFun l j).symm ▸ mul_nonneg (by exact_mod_cast q.1) ((h.1 a).1 j).le
      exact_mod_cast z
    change (Int.toNat (A.2 j):ℝ) = _
    rw [← Int.cast_natCast,Int.toNat_of_nonneg y]
  exact (effective_positive q).ne' (r _ (by omega) _ k)

end
end EPI.Incidence.Coble.GeometricNef
