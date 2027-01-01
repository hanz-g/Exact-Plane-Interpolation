import EPIPaperICommonNefPlaneCoordinates093
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProjectivePlane
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Blowup.Picard
import TauCeti.AlgebraicGeometry.Blowup.Point.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed
import TauCeti.AlgebraicGeometry.Blowup.Projective

/-! I, 9.2. The symmetric plane and one further point, with total transforms. -/

namespace EPI.Incidence.Coble.GeometricNef.Points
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
open Filter Topology
open EPI.Directional EPI.Quartet.Asymptotic BiranII
open scoped Classical
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

section
/-! I, 9.2. The symmetric projective plane and its twists. -/
open TauCeti.SymmetricAlgebra
open AlgebraicGeometry.Proj
variable {V : Type u} [AddCommGroup V] [Module K V]

/-- The initial plane has no marked points. The only coordinate is the twist. -/
def plane (hV : Module.finrank K V = 3) : PlaneData K (Fin 0) (Proj (homogeneousSubmodule K V)) := by
  have h : 2 ≤ Module.finrank K V := by omega
  refine ⟨(picardTwistEquiv h).symm.toAddMonoidHom.comp (AddMonoidHom.fst _ _),
    fun L => ⟨(picardTwistEquiv h L,0), (picardTwistEquiv h).symm_apply_apply L⟩, ?_, ?_⟩
  · intro d m
    change 2 * euler K ((picardTwistEquiv h).symm d).toMul = _
    rw [picardTwistEquiv_symm_apply, toMul_ofMul,
      lineBundleClass_twistingSheaf_eq_zpow K V d]
    simpa using two_mul_eulerCharBelow_zpow_twistingSheaf_one hV d
  · change 0 < betti K ((picardTwistEquiv h).symm 1).toMul 0
    rw [picardTwistEquiv_symm_apply, toMul_ofMul, betti_mk]
    have := Module.finite_of_finrank_eq_succ hV
    have q := finrank_cohomology_zero_twistingSheaf 1 (Module.finBasisOfFinrankEq K V hV)
    exact lt_of_lt_of_eq (by norm_num [Nat.multichoose] : 0 < (Fintype.card (Fin 3)).multichoose 1) q.symm

theorem plane_twist (hV : Module.finrank K V = 3) (d : ℤ) :
    signedClass (plane K hV) d 0 = mk ⟨twistingSheaf (homogeneousSubmodule K V) d, inferInstance⟩ :=
  congrArg Additive.toMul (picardTwistEquiv_symm_apply (show 2 ≤ Module.finrank K V by omega) d)
end

section
/-! I, 9.2. The geometric exceptional generator, pullback and signed Euler change. -/
open TopologicalSpace AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)
variable {p : X} (hp : IsClosed ({p} : Set X)) (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
variable [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [TauCeti.AlgebraicGeometry.IsRegular X]
include hp hdim

theorem picard_step :
    ∃ e : Additive (LineBundleClass X) × ℤ ≃+ Additive (LineBundleClass (vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)).blowup),
      ∀ a, (e a).toMul = LineBundleClass.pullback (vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)).blowupToBase a.1.toMul *
        (vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)).blowupExceptionalClass ^ a.2 := by
  rw [← Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p]
  exact ⟨X.picardPointBlowupEquiv hp hdim, X.picardPointBlowupEquiv_apply_toMul hp hdim⟩

variable [(vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)).blowup.Over (Spec (.of K))] [(vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)).blowupToBase.IsOver (Spec (.of K))]

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
theorem pull_betti (A : LineBundleClass X) (n : ℕ) :
    betti K (LineBundleClass.pullback (vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)).blowupToBase A) n = betti K A n := by
  obtain ⟨L,rfl⟩ := mk_surjective A
  rw [LineBundleClass.pullback_mk, betti_mk, betti_mk]
  exact ((vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)).blowupToBase.cohomologyPullbackLinearEquivOfIsIsoApp K
    (isIso_app_blowupToBase_vanishingIdeal_closure_singleton hp hdim)
    (isZero_higherDirectImage_blowupToBase_vanishingIdeal_closure_singleton hp hdim)
    (⟨L.obj, inferInstance, inferInstance⟩ : FiniteLocallyFreeSheaf X) n).finrank_eq.symm

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
theorem euler_step [IsAlgClosed K] [IsProper (X ↘ Spec (.of K))]
    (A : LineBundleClass X) (m : ℤ) :
    2 * euler K (LineBundleClass.pullback (vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)).blowupToBase A *
      (vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)).blowupExceptionalClass ^ (-m)) = 2 * euler K A - m*(m+1) := by
  have h := TauCeti.AlgebraicGeometry.two_mul_eulerCharBelow_pointBlowup_exceptional_twist_sub_base
    p K hp hdim A (-m) (N:=3) le_rfl
  rw [(X ↘ Spec (.of K)).residueDegree_eq_one_of_isClosed hp, Nat.cast_one, one_mul] at h
  rw [blowupExceptionalClass_def, inv_zpow, ← zpow_neg]
  unfold euler
  linear_combination h
end

section
/-! I, 9.2. Coordinates for one more total transform. -/
variable {K} {n : ℕ} (Y : PlaneData K (Fin n) X)

/-- The head is the most recent exceptional divisor. -/
def addPoint :
    (ℤ × (Fin (n+1) → ℤ)) →+ Additive (LineBundleClass X) × ℤ where
  toFun z := (Y.classes (z.1, fun i => z.2 i.succ), -z.2 0)
  map_zero' := Prod.ext (map_zero Y.classes) neg_zero
  map_add' a b := Prod.ext (map_add Y.classes (a.1,fun i => a.2 i.succ)
    (b.1,fun i => b.2 i.succ)) (neg_add _ _)

theorem addPoint_onto : Function.Surjective (addPoint Y) := by
  rintro ⟨A,m⟩
  obtain ⟨⟨d,b⟩, rfl⟩ := Y.onto A
  refine ⟨(d, Fin.cons (-m) b), ?_⟩
  simp [addPoint]
end

section
/-! I, 9.2. Each new marked point on the previous top admits signed coordinates. -/
open TopologicalSpace AlgebraicGeometry.Scheme.IdealSheafData
variable {p : X} (hp : IsClosed ({p} : Set X)) (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
variable [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [TauCeti.AlgebraicGeometry.IsRegular X]
variable [(vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)).blowup.Over (Spec (.of K))] [(vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)).blowupToBase.IsOver (Spec (.of K))]
variable [IsAlgClosed K] [IsProper (X ↘ Spec (.of K))]
variable {K} {n : ℕ} (Y : PlaneData K (Fin n) X)
include hp hdim

/-- Realise the entire marking on the next blowup, with a formula for
every signed class, even if the new point is infinitely near. -/
theorem extend :
    ∃ W : PlaneData K (Fin (n+1)) (vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)).blowup,
      ∀ d m, signedClass W d m =
        LineBundleClass.pullback (vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)).blowupToBase
          (signedClass Y d (fun i => m i.succ)) * (vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)).blowupExceptionalClass ^ (-m 0) := by
  obtain ⟨e,he⟩ := picard_step hp hdim
  let c := e.toAddMonoidHom.comp (addPoint Y)
  have h (d : ℤ) (m : Fin (n+1) → ℤ) :
      (c (d,m)).toMul = LineBundleClass.pullback (vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)).blowupToBase
        (signedClass Y d (fun i => m i.succ)) * (vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)).blowupExceptionalClass ^ (-m 0) :=
    he (addPoint Y (d,m))
  refine ⟨⟨c, e.surjective.comp (addPoint_onto Y), ?_, ?_⟩, h⟩
  · intro d m
    rw [h, euler_step K hp hdim]
    unfold signedClass
    rw [Y.euler_eq, Fin.sum_univ_succ]
    ring
  · rw [h, Pi.zero_apply, neg_zero, zpow_zero, mul_one, pull_betti K hp hdim]
    exact Y.line_section
end

end
end EPI.Incidence.Coble.GeometricNef.Points
