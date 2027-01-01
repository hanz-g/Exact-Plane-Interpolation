import EPIPaperICommonTraceCupPairing094
import EPIPaperICommonNormalDirectionsTangentMap094
import EPIPaperICommonTraceCoherentDuality094

/-! I 2.6. Twisted forms and degree-one adjoint vanishing for effective nef big classes. -/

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

section
/-! Paper I, Proposition 2.6. Identify dual morphisms with sections of twisted forms. -/
variable (W : InvertibleSheaf X) (F : X.Modules)

/-- Global twisted covectors are maps into the value line. The
adjunction uses the invertibility of W, not local freeness of F. -/
def twistedForms : Cohomology (functional F ⊗ W.obj) 0 ≃ (F ⟶ W.obj) := by
  let N := functional F
  let U : X.Modules := 𝟙_ X.Modules
  let e := W.tensorRightDualEquivalence.toAdjunction
  let a : (U ⟶ N ⊗ W.obj) ≃ (U ⊗ W.dual.obj ⟶ N) := (e.homEquiv U N).symm
  let b : (W.dual.obj ⟶ N) ≃ (F ⊗ W.dual.obj ⟶ U) :=
    ⟨uncurry,curry,curry_uncurry,uncurry_curry⟩
  let c : (F ⊗ W.dual.obj ⟶ U) ≃ (F ⟶ U ⊗ W.obj) := e.homEquiv F U
  exact (cohomologyZeroEquiv (N ⊗ W.obj)).toEquiv.trans
    ((N ⊗ W.obj).unitHomEquivTop.symm.trans
      (a.trans ((Iso.homCongr (λ_ W.dual.obj) (Iso.refl N)).trans
        (b.trans (c.trans (Iso.homCongr (Iso.refl F) (λ_ W.obj)))))))

theorem dual_subsingleton {V : Type*} [AddCommGroup V] [Module K V] :
    Subsingleton V ↔ Subsingleton (Module.Dual K V) := by
  constructor
  · intro h
    exact ⟨fun f g => LinearMap.ext (fun x => by rw [h.elim x 0,map_zero,map_zero])⟩
  intro h
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  by_contra ne
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero K ne
  exact hf (by rw [h.elim f 0];rfl)
end

section
/-! Paper I, Proposition 2.6. Twisted forms criterion and top Betti numbers. -/
open Filter
variable [X.IsProjectiveOver K] [IsIntegral X] [IsAlgClosed K]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {ι : Type*} [Fintype ι] (P : PlaneData K ι X)
  (b : betti K (1 : LineBundleClass X) 1 = 0)
  {W : InvertibleSheaf X} (h : mk W = canonicalClass P)
  {t : Module.Dual K (Cohomology W.obj 2)} (ht : t ≠ 0)
include d b h ht

/-- The form of top duality used in the simultaneous normal-directions
test. It does not require a separate local freeness result for F. -/
theorem forms_criterion (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    Subsingleton (Cohomology F 2) ↔ Subsingleton (Cohomology (functional F ⊗ W.obj) 0) := by
  have z := trace_duality d P b h ht F
  exact (dual_subsingleton (K:=K)).trans
    ((Equiv.ofBijective (pairing t F) z).subsingleton_congr.symm.trans
      (twistedForms W F).subsingleton_congr.symm)

/-- The numerical top-degree formula for every line bundle. -/
theorem top_betti (L : InvertibleSheaf X) :
    betti K (mk L) 2 = betti K (mk W * (mk L)⁻¹) 0 := by
  have q : Function.Bijective (linePair t L) := by
    have e := trace_duality d P b h ht L.obj
    rw [show ⇑(linePair t L) =
        (pairing t L.obj) ∘ (L.cohomologyZeroTensorDualEquivHom W.obj) from
      funext (linePair_eq t L)]
    exact e.comp (L.cohomologyZeroTensorDualEquivHom W.obj).bijective
  have s := (LinearEquiv.ofBijective _ q).finrank_eq
  have e := (cohomologyBaseLinearEquivOfIso K (W.tensorProductObjIso L.dual) 0).finrank_eq
  rw [LineBundleClass.inv_mk,← LineBundleClass.mk_tensorProduct,betti_mk,betti_mk,e,s]
  unfold Module.Dual
  rw [Module.finrank_linearMap K K,Module.finrank_self,mul_one]
end

section
/-! Paper I, Proposition 2.6. Numerical middle duality and effective adjoint vanishing. -/
open Filter
variable [X.IsProjectiveOver K] [IsIntegral X] [IsAlgClosed K]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {ι : Type*} [Fintype ι] (P : PlaneData K ι X)
  (b : betti K (1 : LineBundleClass X) 1 = 0)
  {W : InvertibleSheaf X} (h : mk W = canonicalClass P)
  {t : Module.Dual K (Cohomology W.obj 2)} (ht : t ≠ 0)
include d b h ht

theorem dual_betti (A : LineBundleClass X) :
    betti K A 2 = betti K (canonicalClass P * A⁻¹) 0 := by
  obtain ⟨L,rfl⟩ := mk_surjective A
  exact (top_betti d P b h ht L).trans (by rw [h])

/-- Middle-degree equality for any integral class, including those
which have no effective representative. -/
theorem middle_betti (A : LineBundleClass X) :
    betti K A⁻¹ 1 = betti K (canonicalClass P * A) 1 := by
  have q := dual_euler P A
  rw [surface_euler,surface_euler,dual_betti d P b h ht A⁻¹,
    dual_betti d P b h ht (canonicalClass P * A),inv_inv,mul_inv,
    ← mul_assoc,mul_inv_cancel,one_mul] at q
  omega

/-- A first adjoint vanishing consequence. The effectivity hypothesis
is kept explicit, since it is not automatic for every nef and big class. -/
theorem effective_adjoint (A : LineBundleClass X)
    (eff : Additive.ofMul A ∈ X.effectiveClasses)
    (nef : ∀ B : Additive (LineBundleClass X), B ∈ X.effectiveClasses →
      0 ≤ classIntersectionNumber K X B.toMul A)
    (big : 0 < classIntersectionNumber K X A A) :
    betti K (canonicalClass P * A) 1 = 0 := by
  obtain ⟨H,a⟩ := Scheme.IsProjectiveOver.exists_isAmple K X
  rw [← middle_betti d P b h ht A]
  exact effective_vanish d a P b A eff nef big
end

end
end EPI.Incidence.SurfaceTrace
