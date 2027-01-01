import EPIPaperICommonTraceLogCanonical094
import EPIPaperICommonNestedPlaneFamily094
import EPIPaperICommonMotionAmbientVanishing094

/-! I 2.6. Cohomology and translation coordinates of exceptional curves. -/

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
open MonoidalCategory CategoryTheory.Limits
open MonoidalClosed EPI.Incidence.NormalDirections.Tangent
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
open EPI.Incidence.NormalDirections.Nested
open TauCeti.AlgebraicGeometry.BlowupTower
open EPI.Incidence.NormalDirections EPI.Incidence.PlaneMotion

section
/-! Paper I, Proposition 2.6. Cohomology of an exceptional curve from signed coordinates. -/
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  {ι : Type*} [Fintype ι] (P : PlaneData K ι X)
  (dim : topologicalKrullDim X ≤ 2)

include dim in
theorem exceptional_numbers (i : ι) :
    let E := signedClass P 0 (-Pi.single i 1)
    classIntersectionNumber K X E E = -1 ∧ euler K E = 1 := by
  have q : 2 * euler K (signedClass P 0 (-Pi.single i 1)) =
      (0+1)*(0+2) - ∑ j, (-Pi.single i (1:ℤ) : ι → ℤ) j *
        ((-Pi.single i (1:ℤ) : ι → ℤ) j + 1) := P.euler_eq _ _
  have aux : ∀ j : ι, (-Pi.single i (1:ℤ) : ι → ℤ) j *
      ((-Pi.single i (1:ℤ) : ι → ℤ) j + 1) = 0 := by
    intro j
    by_cases h : j = i
    · subst j
      simp
    simp [Pi.single_eq_of_ne h]
  simp only [aux, Finset.sum_const_zero,sub_zero] at q
  dsimp only
  refine ⟨?_, by omega⟩
  rw [pairing_int P dim, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  simp

variable [GeometricallyIntegral (X ↘ Spec (.of K))]
  {I : X.IdealSheafData} [IsIntegral I.subscheme]
  [SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of K))]
  [GeometricallyIntegral (I.subscheme ↘ Spec (.of K))]

include dim in
theorem exceptional_cohomology (a : Acyclic X) (h : I.IsEffectiveCartier)
    (i : ι) (e : Coble.SectionCurve.divisor h = signedClass P 0 (-Pi.single i 1)) :
    Subsingleton (Cohomology (normal I) 1) ∧
    Subsingleton (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) := by
  have t := exceptional_numbers P dim i
  dsimp only at t
  rw [← e] at t
  obtain ⟨r,b,u,v⟩ := section_cohomology a dim h (by rw [t.1]; decide)
  have w : euler K (mk (divLine h)) = 1 := t.2
  have : Subsingleton (Cohomology (divLine h).obj 2) := v 0
  rw [surface_euler,betti_mk,betti_mk,betti_mk,r,
    Module.finrank_zero_of_subsingleton (M := Cohomology (divLine h).obj 2)] at w
  rw [t.1] at u
  have co : Subsingleton (Cohomology (divLine h).obj 1) :=
    Module.finrank_zero_iff.mp (by omega : Module.finrank K (Cohomology (divLine h).obj 1) = 0)
  exact ⟨b.2.subsingleton, Module.finrank_zero_iff.mp
    (by omega : Module.finrank K (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) = 0)⟩
end

section
/-! Paper I, Proposition 2.6. Removing the exceptional logarithmic condition in positive degrees. -/
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  [GeometricallyIntegral (X ↘ Spec (.of K))]
  {ι : Type*} [Fintype ι] (P : PlaneData K ι X)
  (dim : topologicalKrullDim X ≤ 2) (a : Acyclic X)
  (E : ι → X.IdealSheafData) [HasBiproduct (branches E)]
  [∀ i, IsIntegral (E i).subscheme]
  [∀ i, SmoothOfRelativeDimension 1 ((E i).subscheme ↘ Spec (.of K))]
  [∀ i, GeometricallyIntegral ((E i).subscheme ↘ Spec (.of K))]
  (h : ∀ i, (E i).IsEffectiveCartier)
  (cl : ∀ i, Coble.SectionCurve.divisor (h i) = signedClass P 0 (-Pi.single i 1))

include dim a cl in
theorem exceptional_normals (d : ℕ) :
    Subsingleton (Cohomology (⨁ (branches E)) (d+1)) := by
  have : ∀ i, Subsingleton (Cohomology (normal (E i)) (d+1)) := by
    intro i
    cases d with
    | zero => exact (exceptional_cohomology P dim a (h i) i (cl i)).1
    | succ n =>
      exact normal_higher K dim (h i)
        (EPI.ExtRow.Thickening.frames_line (divLine (h i))) (normalIso (h i)) n
  exact (normalCohomology K E (d+1)).injective.subsingleton

include dim a cl in
/-- On a plane with distinct marked centres, the logarithmic tangent
of the exceptional curves maps onto all surface deformations and
induces an isomorphism in degree two. -/
theorem remove_exceptional (s : (logSequence K E).ShortExact) :
    Function.Surjective (cohomologyMap (logSequence K E).f 1) ∧
    Function.Bijective (cohomologyMap (logSequence K E).f 2) := by
  have b := exceptional_normals P dim a E h cl
  exact ⟨fun y => (exact_cohomologyMap_cohomologyMap s 1 y).mp ((b 0).elim _ _),
    cohomologyMap_f_bijective s 1 2 rfl (b 0) (b 1)⟩
end

section
/-! Paper I, Proposition 2.6. Two velocity coordinates on every exceptional curve. -/
variable {ι : Type*} (E : ι → X.IdealSheafData)

/-- Two velocity coordinates on each exceptional curve. We take the
pushforward of the actual structure line of that curve. -/
abbrev motionLines (j : ι × Fin 2) : X.Modules :=
  (pushforward (E j.1).subschemeι).obj
    (InvertibleSheaf.trivial (E j.1).subscheme).obj

abbrev motionTarget [HasBiproduct (motionLines E)] := ⨁ (motionLines E)

variable (K) [Fintype ι] [HasBiproduct (motionLines E)]

omit [Fintype ι] in
def readMotionLine (j : ι × Fin 2) (q : ℕ) :
    Cohomology (motionLines E j) q ≃ₗ[K]
      Cohomology (InvertibleSheaf.trivial (E j.1).subscheme).obj q := by
  let _ := overClosed K (E j.1)
  let _ : (E j.1).subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  exact (E j.1).subschemeι.cohomologyPushforwardBaseLinearEquiv K
    (InvertibleSheaf.trivial (E j.1).subscheme).obj q

def readMotions (q : ℕ) :
    Cohomology (motionTarget E) q ≃
      (∀ j : ι × Fin 2, Cohomology (InvertibleSheaf.trivial (E j.1).subscheme).obj q) :=
  (cohomologyBiproductLinearEquiv K (motionLines E) q).toEquiv.trans
    (Equiv.piCongrRight (fun j => (readMotionLine K E j q).toEquiv))

theorem readMotions_apply (q : ℕ) (z : Cohomology (motionTarget E) q) (j : ι × Fin 2) :
    readMotions K E q z j =
      readMotionLine K E j q
        (cohomologyMapBaseLinear K X (biproduct.π (motionLines E) j) q z) := rfl

variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  [GeometricallyIntegral (X ↘ Spec (.of K))]
  (P : PlaneData K ι X) (dim : topologicalKrullDim X ≤ 2) (a : Acyclic X)
  [∀ i, IsIntegral (E i).subscheme]
  [∀ i, SmoothOfRelativeDimension 1 ((E i).subscheme ↘ Spec (.of K))]
  [∀ i, GeometricallyIntegral ((E i).subscheme ↘ Spec (.of K))]
  (h : ∀ i, (E i).IsEffectiveCartier)
  (cl : ∀ i, Coble.SectionCurve.divisor (h i) = signedClass P 0 (-Pi.single i 1))

include dim a cl in
theorem motion_H1 : Subsingleton (Cohomology (motionTarget E) 1) := by
  have subs : ∀ i, Subsingleton (Cohomology (InvertibleSheaf.trivial (E i).subscheme).obj 1) :=
    fun i => (exceptional_cohomology P dim a (h i) i (cl i)).2
  refine ⟨fun x y => (readMotions K E 1).injective ?_⟩
  funext j
  exact (subs j.1).elim _ _
end

section
/-! Paper I, Proposition 2.6. Global velocities are constants along the exceptional curves. -/
variable (K) {ι : Type*} [Fintype ι] (E : ι → X.IdealSheafData)
  [HasBiproduct (motionLines E)] [X.IsProjectiveOver K]
  [∀ i, GeometricallyIntegral ((E i).subscheme ↘ Spec (.of K))]

/-- Every velocity on an entire exceptional curve is constant. -/
theorem motion_constants (z : Cohomology (motionTarget E) 0) :
    ∃ v : ι × Fin 2 → K, ∀ j : ι × Fin 2,
      trivialCohomologyZeroBaseLinearEquiv K (E j.1).subscheme
        (readMotions K E 0 z j) =
        baseRingToGlobalSections K (E j.1).subscheme (v j) := by
  refine Classical.axiomOfChoice (β := fun _ : ι × Fin 2 => K)
    (r := fun j c => trivialCohomologyZeroBaseLinearEquiv K (E j.1).subscheme
      (readMotions K E 0 z j) = baseRingToGlobalSections K (E j.1).subscheme c) ?_
  intro j
  have r : Module.finrank K (Cohomology (InvertibleSheaf.trivial (E j.1).subscheme).obj 0) = 1 :=
    finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral K
  obtain ⟨c,hc⟩ := ((finrank_cohomology_zero_trivial_eq_one_iff_bijective K).mp r).2
    (trivialCohomologyZeroBaseLinearEquiv K (E j.1).subscheme (readMotions K E 0 z j))
  exact ⟨c,hc.symm⟩
end

end
end EPI.Incidence.SurfaceTrace
