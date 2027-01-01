import EPIPaperICommonTraceCartierMaps094

/-! I 2.6. Top duality for lines with equal ranks. -/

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
/-! Paper I, Proposition 2.6. Top trace and the linear pairing with sections. -/
variable {F G D : X.Modules} (t : Module.Dual K (Cohomology D 2))

/-- Pull back a chosen trace along the map in top cohomology. -/
def pairing (F : X.Modules) : (F ⟶ D) →+ Module.Dual K (Cohomology F 2) where
  toFun f := t.comp (cohomologyMapBaseLinear K X f 2)
  map_zero' := by rw [cohomologyMapBaseLinear_zero,LinearMap.comp_zero]
  map_add' f g := by rw [cohomologyMapBaseLinear_add,LinearMap.comp_add]

theorem pre_pair (f : F ⟶ G) (g : G ⟶ D) :
    pairing t F (f ≫ g) = (pairing t G g).comp (cohomologyMapBaseLinear K X f 2) := by
  change t.comp _ = _
  rw [cohomologyMapBaseLinear_comp]
  rfl

theorem detects (ht : t ≠ 0) {f : F ⟶ D} (q : topOnto f) :
    pairing t F f ≠ 0 := by
  intro h
  apply ht
  ext x
  obtain ⟨y,rfl⟩ := q x
  exact LinearMap.congr_fun h y

/-- Linearity in the degree-zero variable follows from the cup product
construction, without putting a second scalar structure on Hom. -/
def linePair (L : InvertibleSheaf X) :
    Cohomology (D ⊗ L.dual.obj) 0 →ₗ[K] Module.Dual K (Cohomology L.obj 2) :=
  (LinearMap.compRight K
    (t.comp (cohomologyMapBaseLinear K X (L.tensorDualEvaluation D) 2))).comp
      (cohomologyCupZeroLeft K (D ⊗ L.dual.obj) L.obj 2)

theorem linePair_eq (L : InvertibleSheaf X) (s : Cohomology (D ⊗ L.dual.obj) 0) :
    linePair t L s = pairing t L.obj (L.cohomologyZeroTensorDualEquivHom D s) := by
  rw [InvertibleSheaf.cohomologyZeroTensorDualEquivHom_apply,pre_pair]
  rfl
end

section
/-! Paper I, Proposition 2.6. Duality for lines with complementary Betti numbers. -/
variable [X.IsProjectiveOver K] [IsIntegral X] (d : topologicalKrullDim X ≤ 2)
  {W : InvertibleSheaf X} {t : Module.Dual K (Cohomology W.obj 2)} (ht : t ≠ 0)
  (L : InvertibleSheaf X)
include d ht

theorem injective_lines : Function.Injective (pairing t L.obj) := by
  rw [injective_iff_map_eq_zero]
  intro f e
  by_contra ne
  exact detects t ht (top_lines (K:=K) d L W f ne) e

theorem bijective_lines
    (q : betti K (mk L) 2 = betti K (mk W * (mk L)⁻¹) 0) :
    Function.Bijective (pairing t L.obj) := by
  have i := injective_lines d ht L
  refine ⟨i,?_⟩
  let N := W.obj ⊗ L.dual.obj
  have e := cohomologyBaseLinearEquivOfIso K (W.tensorProductObjIso L.dual) 0
  have : Module.Finite K (Cohomology N 0) := Module.Finite.equiv e
  have r : Module.finrank K (Cohomology N 0) = Module.finrank K (Module.Dual K
      (Cohomology L.obj 2)) := by
    rw [LineBundleClass.inv_mk,← LineBundleClass.mk_tensorProduct,betti_mk,betti_mk] at q
    unfold Module.Dual
    rw [Module.finrank_linearMap K K,Module.finrank_self,mul_one,q]
    exact e.finrank_eq.symm
  have j : Function.Injective (linePair t L) := by
    intro x y h
    rw [linePair_eq,linePair_eq] at h
    exact (L.cohomologyZeroTensorDualEquivHom W.obj).injective (i h)
  intro y
  obtain ⟨x,rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank r).mp j y
  exact ⟨L.cohomologyZeroTensorDualEquivHom W.obj x,(linePair_eq t L x).symm⟩
end

end
end EPI.Incidence.SurfaceTrace
