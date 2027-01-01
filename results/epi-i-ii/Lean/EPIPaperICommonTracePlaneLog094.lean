import EPIPaperICommonTraceAdjoint094
import EPIPaperICommonNestedMarkedPlane094
import EPIPaperICommonNestedFamily094
import EPIPaperICommonCoarseCoherentHom
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite

/-! I 2.6. Actual duality on plane towers and logarithmic one-forms. -/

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

section
/-! Paper I, Proposition 2.6. Duality and twisted forms on the actual plane tower. -/
variable [IsAlgClosed K] {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ}
  (hV : Module.finrank K V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
  (hT : IsRegularPointTower _ T) [T.toBase.IsOver (Spec (.of K))]
  {W : InvertibleSheaf X}
  (hW : mk W = totalClass (line K V) T (-3) (fun _ => -1))
include hV hT

omit [IsAlgClosed K] in
theorem tower_regular : betti K (1 : LineBundleClass X) 1 = 0 := by
  have a := tower_acyclic K hV T hT 0
  have : Subsingleton (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr
      (InvertibleSheaf.trivialObjIsoUnit X) 1).mpr a
  rw [← LineBundleClass.mk_trivial,betti_mk]
  exact Module.finrank_zero_of_subsingleton

include hW in
/-- On an actual plane tower, the class -3H + ∑Eᵢ represents the
dual of H² on all coherent sheaves, by the same trace for every sheaf. -/
theorem plane_duality :
    ∃ t : Module.Dual K (Cohomology W.obj 2), t ≠ 0 ∧
    ∀ F : X.Modules, F.IsQuasicoherent → F.IsFiniteType → Function.Bijective (pairing t F) := by
  obtain ⟨i,j,s,P,m⟩ := marked_plane K hV T hT
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of K))
  have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of K))
  have d := topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of K)) (n:=2)
  have e : mk W = canonicalClass P := hW.trans (m _ _).symm
  obtain ⟨t,u⟩ := nonzero_trace d T P (m 1 0) hV W e
  exact ⟨t,u,fun F _ _ => trace_duality d P (tower_regular hV T hT) e u F⟩

include hW in
theorem plane_forms (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    Subsingleton (Cohomology F 2) ↔ Subsingleton (Cohomology (functional F ⊗ W.obj) 0) := by
  obtain ⟨t,_,q⟩ := plane_duality hV T hT hW
  exact (dual_subsingleton (K:=K)).trans
    ((Equiv.ofBijective (pairing t F) (q F inferInstance inferInstance)).subsingleton_congr.symm.trans
      (twistedForms W F).subsingleton_congr.symm)
end

section
/-! Paper I, Proposition 2.6. Coherence for the actual tangent and logarithmic sheaves. -/
variable [X.IsProjectiveOver K] [Smooth (X ↘ Spec (.of K))] {J : Type*}
  [Fintype J] (C : J → X.IdealSheafData) (d : ∀ j, (C j).IsEffectiveCartier)

theorem coherent_tangent : (tangent K X).IsFinitePresentation := by
  have : AlgebraicGeometry.IsNoetherian X :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))
  exact EPI.FastChain.Coarse.finite_dual (X.relativeDifferentials K)

include d in
theorem coherent_log : (logTangent K C).IsFinitePresentation := by
  have : AlgebraicGeometry.IsNoetherian X :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have := coherent_tangent (K:=K) (X:=X)
  let : ∀ j, (conormal (C j)).IsFinitePresentation := fun j => conormal_finite (d j)
  have : ∀ j, (branches C j).IsFinitePresentation := by
    intro j
    let _ := overClosed K (C j)
    have : (C j).subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
    have := Scheme.IsProjectiveOver.of_isClosedImmersion K (C j).subschemeι
    have : AlgebraicGeometry.IsNoetherian (C j).subscheme :=
      TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType ((C j).subscheme ↘ Spec (.of K))
    have : (normal (C j)).IsFinitePresentation :=
      EPI.FastChain.Coarse.finite_dual (conormal (C j))
    exact isFinitePresentation_pushforward_of_isFinite _ (normal (C j))
  have : (⨁ branches C).IsFinitePresentation := isFinitePresentation_biproduct _
  exact isFinitePresentation_kernel (normalSum K C)
end

section
/-! Paper I, Proposition 2.6. Logarithmic one-forms in the simultaneous normal-directions test. -/
variable [IsAlgClosed K] {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ}
  (hV : Module.finrank K V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
  (hT : IsRegularPointTower _ T) [T.toBase.IsOver (Spec (.of K))]
  {W : InvertibleSheaf X}
  (hW : mk W = totalClass (line K V) T (-3) (fun _ => -1))
  [X.IsProjectiveOver K] [Smooth (X ↘ Spec (.of K))]
  {S Y : Scheme.{u}} [S.Over (Spec (.of K))]
  (s : Spec (.of K) ⟶ S) (p : Y ⟶ S) [Smooth p] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of K)) p s)
  {J : Type*} [Fintype J] (C : J → X.IdealSheafData)
  [∀ a, IsIntegral (C a).subscheme]
  [∀ a, SmoothOfRelativeDimension 1 ((C a).subscheme ↘ Spec (.of K))]
  (d : ∀ a, (C a).IsEffectiveCartier)
  (negative : ∀ a, classIntersectionNumber K X
    (EPI.Incidence.Coble.SectionCurve.divisor (d a))
    (EPI.Incidence.Coble.SectionCurve.divisor (d a)) < 0)
include hV hT hW negative

/-- In the SNC case the logarithmic one-forms are dual to the
derivations preserving the component ideals (see log_cartier).
This criterion applies to any KS-surjective family on this tower
with unobstructed ambient tangent sheaf. -/
theorem negative_log_forms (snc : ∀ x, CrossingsAt K C x)
    (h₂ : Subsingleton (Cohomology (tangent K X) 2))
    (surj : Function.Surjective (kodairaSpencer K s p b)) :
    Realizes K s p b C ↔
      Subsingleton (Cohomology (functional (logTangent K C) ⊗ W.obj) 0) := by
  have := coherent_log (K:=K) C d
  exact (negative_log K s p b C d negative snc h₂ surj).trans
    (plane_forms hV T hT hW (logTangent K C))
end

end
end EPI.Incidence.SurfaceTrace
