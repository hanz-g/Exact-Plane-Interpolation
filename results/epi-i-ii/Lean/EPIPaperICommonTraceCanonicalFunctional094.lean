import EPIPaperICommonTraceAsymptotic094
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import EPIPaperICommonNefPlaneTower093
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! I 2.6. Construct the trace on a marked plane tower. -/

namespace EPI.Incidence.SurfaceTrace
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact

section
/-! Paper I, Proposition 2.6. A pullback degree test for canonical sections. -/
open Filter
open TauCeti.AlgebraicGeometry.BlowupTower
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
open CategoryTheory.Limits

variable {Y : Scheme.{u}} [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- Test a putative effective class against an ample class plus a large
multiple of a pullback, so no nef pullback API is needed. -/
theorem empty_against_pullback [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ Y)
    {B : LineBundleClass Y} (a : B.IsAmple) (D : LineBundleClass X)
    (neg : classIntersectionNumber K X D (LineBundleClass.pullback f B) < 0) :
    betti K D 0 = 0 := by
  by_contra ne
  have eff := effective_of_sections K (Nat.pos_of_ne_zero ne)
  obtain ⟨A,hA⟩ := Scheme.IsProjectiveOver.exists_isAmple K X
  let d := classIntersectionNumber K X D (mk A)
  obtain ⟨n,h,p⟩ := (((hA.isRelativelyAmple f).eventually_isAmple_mul_pullback_pow a).and
    (eventually_gt_atTop d.toNat)).exists
  have q := classIntersectionNumber_nonneg_of_mem_effectiveClasses K dim eff h
  change 0 ≤ classIntersectionNumber K X D (mk A * LineBundleClass.pullback f B ^ n) at q
  rw [classIntersectionNumber_mul_right K dim.le,← zpow_natCast,
    classIntersectionNumber_zpow_right K dim.le] at q
  have t := mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt neg) (Int.natCast_nonneg n)
  simp only [zero_sub,mul_neg,mul_one] at t
  unfold d at p
  omega

omit [X.Over (Spec (.of K))] [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] in
theorem total_line (L : LineBundleClass Y) {n : ℕ} (T : BlowupTower Y n X) :
    totalClass L T 1 0 = LineBundleClass.pullback T.toBase L := by
  induction T with
  | nil => simp [totalClass,toBase,LineBundleClass.pullback_id]
  | snoc T I ih =>
    rw [totalClass_step,toBase_snoc,← LineBundleClass.pullback_comp]
    change LineBundleClass.pullback I.blowupToBase (totalClass L T 1 0) *
      I.blowupExceptionalClass ^ (-(0:ℤ)) = _
    rw [ih,neg_zero,zpow_zero,mul_one]
end

section
/-! Paper I, Proposition 2.6. Existence of a nonzero trace on the top group. -/
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (dim : topologicalKrullDim X = 2)
  {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ}
  (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
  (P : PlaneData K (Fin n) X)
  (h : signedClass P 1 0 = totalClass (line K V) T 1 0)
  (hV : Module.finrank K V = 3)
include h dim hV

theorem empty_canonical : betti K (canonicalClass P) 0 = 0 := by
  have := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=K) (by omega)
  have a : (line K V).IsAmple := TauCeti.SymmetricAlgebra.isAmple_twistingSheaf K V
    (n := 1) (by decide)
  apply empty_against_pullback dim T.toBase a
  rw [← total_line,← h,canonicalClass,pairing_int P dim.le]
  simp

theorem nonzero_trace (W : InvertibleSheaf X) (hw : mk W = canonicalClass P) :
    ∃ t : Module.Dual K (Cohomology W.obj 2), t ≠ 0 := by
  have p := upper_of_empty K (empty_canonical dim T P h hV)
  rw [chi_canonical,← hw,betti_mk] at p
  obtain ⟨v,hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R:=K)
    (M:=Cohomology W.obj 2)).mp (by omega)
  obtain ⟨t,ht⟩ := Module.Projective.exists_dual_ne_zero K hv
  exact ⟨t,fun e => ht (by rw [e];rfl)⟩
end

end
end EPI.Incidence.SurfaceTrace
