import EPIPaperICommonTraceCanonicalFunctional094
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.LineBundle.Twisted.DualCohomology
import TauCeti.AlgebraicGeometry.Cohomology.CupProduct

/-! I 2.6. Surjectivity in top cohomology for nonzero maps of lines. -/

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

section
/-! Paper I, Proposition 2.6. Transport of top cohomology surjections. -/
variable {F G D : X.Modules}

/-- A property of the arrow, independent of the scalar field. -/
def topOnto (f : F ⟶ G) := Function.Surjective (cohomologyMap f 2)

theorem top_iso (f : F ⟶ G) [IsIso f] : topOnto f := by
  let e : Cohomology F 2 ≃+ Cohomology G 2 :=
    ((Scheme.Modules.cohomologyFunctor X 2).mapIso (asIso f)).addCommGroupIsoToAddEquiv
  exact e.surjective

theorem top_comp {f : F ⟶ G} {g : G ⟶ D} (a : topOnto f) (b : topOnto g) :
    topOnto (f ≫ g) := by
  intro x
  obtain ⟨y,rfl⟩ := b x
  obtain ⟨z,rfl⟩ := a y
  refine ⟨z,?_⟩
  change (cohomologyFunctor X 2).map (f ≫ g) z = _
  rw [Functor.map_comp]
  rfl

theorem top_cancel {f : F ⟶ G} {g : G ⟶ D} (a : topOnto (f ≫ g)) : topOnto g := by
  intro x
  obtain ⟨y,rfl⟩ := a x
  refine ⟨cohomologyMap f 2 y,?_⟩
  change _ = (cohomologyFunctor X 2).map (f ≫ g) y
  rw [Functor.map_comp]
  rfl

theorem top_transfer {f : F ⟶ G} {M N : X.Modules} (g : M ⟶ N)
    (e : F ≅ M) (d : G ≅ N) (h : f ≫ d.hom = e.hom ≫ g) (q : topOnto f) :
    topOnto g := by
  apply top_cancel (f:=e.hom)
  rw [← h]
  exact top_comp q (top_iso _)
end

section
/-! Paper I, Proposition 2.6. Restriction to an arbitrary effective Cartier divisor. -/
variable [X.IsProjectiveOver K] (d : topologicalKrullDim X ≤ 2)
  {I : X.IdealSheafData} (c : I.IsEffectiveCartier) (W : InvertibleSheaf X)
include K d c

/-- The cokernel of the inclusion has no top cohomology. This works
for a possibly nonreduced or disconnected effective Cartier divisor. -/
theorem restriction_top : Subsingleton (Cohomology (W.obj ⊗ I.pushforwardSubscheme) 2) := by
  let _ := overClosed K I
  let _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have := Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj W
  let M := ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj
  have b := c.topologicalKrullDim_subscheme_le (d:=1) d
  have : Subsingleton (Cohomology M 2) :=
    Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt K M (by
      exact lt_of_le_of_lt b (by norm_num))
  let e : Cohomology (W.obj ⊗ I.pushforwardSubscheme) 2 ≃+
      Cohomology ((Scheme.Modules.pushforward I.subschemeι).obj M) 2 :=
    ((cohomologyFunctor X 2).mapIso (I.tensorPushforwardSubschemeIso E)).addCommGroupIsoToAddEquiv
  exact (Function.Injective.comp (I.subschemeι.cohomologyPushforwardBaseLinearEquiv K
    M 2).injective e.injective).subsingleton

theorem top_ideal : topOnto (W.obj ◁ I.sheafι) := by
  have z := restriction_top (K:=K) d c W
  have q := I.shortExact_tensor_toPushforwardSubscheme W.obj
  intro y
  exact (exact_cohomologyMap_cohomologyMap q 2 y).mp (z.elim _ _)
end

section
/-! Paper I, Proposition 2.6. Surjections induced by nonzero maps between line bundles. -/
open BraidedCategory
variable [X.IsProjectiveOver K] [IsIntegral X] (d : topologicalKrullDim X ≤ 2)
  (L W : InvertibleSheaf X)
include K d

theorem top_twisted_unit (u : L.obj ⟶ 𝟙_ X.Modules) (hu : u ≠ 0) :
    topOnto (u ▷ W.obj) := by
  have := L.mono_of_ne_zero_to_unit u hu
  have c := L.isEffectiveCartier_imageIdealSheaf u
  have g : topOnto (W.obj ◁ u) := by
    have q := top_comp (top_iso (W.obj ◁ u.imageIdealSheafIso.hom))
      (top_ideal (K:=K) d c W)
    have e := (tensorLeft W.obj).map_comp u.imageIdealSheafIso.hom u.imageIdealSheaf.sheafι
    rw [Hom.imageIdealSheafIso_hom_ι] at e
    change topOnto ((tensorLeft W.obj).map u)
    rw [e]
    exact q
  exact top_transfer _ (β_ W.obj L.obj) (β_ W.obj (𝟙_ X.Modules))
    (braiding_naturality_right _ _) g

omit K d [X.IsProjectiveOver K] [IsIntegral X] in
theorem top_untwist {M N : X.Modules} (f : M ⟶ N)
    (h : topOnto ((f ▷ W.dual.obj) ▷ W.obj)) : topOnto f := by
  let E := InvertibleSheaf.tensorRightDualEquivalence W
  exact top_transfer f (E.unitIso.symm.app M) (E.unitIso.symm.app N)
    (E.unitIso.inv.naturality f) h

/-- Any nonzero morphism of lines on an integral projective surface
induces a surjection on top cohomology. -/
theorem top_lines (f : L.obj ⟶ W.obj) (n : f ≠ 0) : topOnto f := by
  let u := InvertibleSheaf.twistedToUnit L W f
  have hu : u ≠ 0 := fun e => n ((InvertibleSheaf.twistedToUnit_eq_zero_iff L W f).mp e)
  have q := top_twisted_unit (K:=K) d (L.tensorProduct W.dual) W u hu
  unfold u at q
  rw [InvertibleSheaf.twistedToUnit_def,comp_whiskerRight,comp_whiskerRight] at q
  apply top_untwist W
  have h := top_comp (top_cancel q) (top_iso (W.evaluationDualIso.inv ▷ W.obj))
  rw [Category.assoc,← comp_whiskerRight,Iso.hom_inv_id,id_whiskerRight,Category.comp_id] at h
  exact h
end

end
end EPI.Incidence.SurfaceTrace
