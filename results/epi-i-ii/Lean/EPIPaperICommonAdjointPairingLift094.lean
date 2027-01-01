import EPIPaperICommonAdjointPolarization094
import EPIConormalExtensionClass
import EPIPaperICommonMotionDualExact094
import EPIPaperICommonAdjointLineFactor094

/-! II 10.2 and 10.4. Lift sections through the dual tensor sequence. -/

namespace EPI.Incidence.Adjoint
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
open EPI.Incidence.SurfaceTrace
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open Scheme.IdealSheafData TopologicalSpace
open EPI.ExtRow
open MonoidalClosed EPI.Incidence.PlaneMotion
open EPI.Incidence.NormalDirections.Tangent

section
/-! Paper II, Lemmas 10.2 and 10.4. Lift against a strictly smaller obstruction space. -/
variable (k : Type u) [Field k] [X.Over (Spec (.of k))]
  {S : ShortComplex X.Modules} (s : S.ShortExact)

include s in
theorem lift_nonzero [Module.Finite k (Cohomology S.X₁ 1)]
    (gap : Module.finrank k (Cohomology S.X₁ 1) < Module.finrank k (Cohomology S.X₃ 0)) :
    ∃ f : unitLine X ⟶ S.X₂, f ≫ S.g ≠ 0 := by
  by_contra! h
  let D := cohomologyδBaseLinear k X s 0 1 rfl
  suffices Function.Injective D from gap.not_ge (LinearMap.finrank_le_finrank_of_injective this)
  refine (injective_iff_map_eq_zero D).mpr fun x e => ?_
  obtain ⟨y,rfl⟩ := (exact_cohomologyMap_cohomologyδ s 0 1 rfl x).mp e
  obtain ⟨u,rfl⟩ := (element_bijective _).2 y
  obtain ⟨v,hv⟩ := (element_bijective _).2 (0 : Cohomology S.X₂ 0)
  have t : cohomologyMap S.g 0 (element u) = cohomologyMap S.g 0 (element v) := by
    rw [map_element,map_element,h,h]
  exact t.trans (by rw [hv,map_zero])

include s in
theorem lower_zero [Module.Finite k (Cohomology S.X₂ 0)]
    (h : Subsingleton (Cohomology S.X₁ 1)) :
    Module.finrank k (Cohomology S.X₃ 0) ≤ Module.finrank k (Cohomology S.X₂ 0) :=
  LinearMap.finrank_le_finrank_of_surjective (f:=cohomologyMapBaseLinear k X S.g 0)
    (cohomologyMap_surjective s 0 1 rfl h)

include s in
theorem upper_one [Module.Finite k (Cohomology S.X₁ 1)]
    (h : Subsingleton (Cohomology S.X₃ 1)) :
    Module.finrank k (Cohomology S.X₂ 1) ≤ Module.finrank k (Cohomology S.X₁ 1) :=
  LinearMap.finrank_le_finrank_of_surjective (f:=cohomologyMapBaseLinear k X S.f 1)
    fun y => (exact_cohomologyMap_cohomologyMap s 1 y).mp (h.elim _ _)
end

section
/-! Paper II, Lemmas 10.2 and 10.4. Read a lifted section as a bilinear pairing. -/
variable {M N R : X.Modules} (i : M ⟶ N)

theorem restriction_pairing
    (g : 𝟙_ X.Modules ⟶ functional (R ⊗ N))
    (n : g ≫ transposeMap (R ◁ i) ≠ 0) :
    ∃ a : N ⟶ functional R, i ≫ a ≠ 0 := by
  refine ⟨curry ((ρ_ (R ⊗ N)).inv ≫ uncurry g),fun h => n ?_⟩
  rw [← curry_natural_left,← Category.assoc,rightUnitor_inv_naturality,
    Category.assoc] at h
  apply uncurry_injective
  unfold transposeMap
  rw [uncurry_pre_app]
  have e := congrArg uncurry h
  rw [uncurry_curry] at e
  apply (cancel_epi (ρ_ (R ⊗ M)).inv).mp
  exact e.trans (by simp [uncurry_eq])
end

section
/-! Paper II, Lemmas 10.2 and 10.4. Control the sections and obstructions of the dual tensor rows. -/
variable (A B : InvertibleSheaf X) (Q : ExtRow A.obj B.obj) (L : InvertibleSheaf X)

theorem mk_tensor (M N : InvertibleSheaf X) : mk (M ⊗ N) = mk M * mk N :=
  (mk_eq_mk_iff.mpr ⟨(M.tensorProductObjIso N).symm⟩).trans (LineBundleClass.mk_tensorProduct _ _)

def twistRow : ExtRow (A ⊗ L).obj (B ⊗ L).obj := by
  let T := tensorRight L.obj
  have e : (Q.sc.map T).ShortExact := Q.short.map_of_exact L.tensorRightDualEquivalence.inverse
  exact ⟨T.obj Q.E,T.map Q.i,T.map Q.p,(Q.sc.map T).zero,e⟩

def twistedDual : ExtRow (B ⊗ L).dual.obj (A ⊗ L).dual.obj :=
  dualLineRow _ _ (twistRow A B Q L)

theorem line_bundle (V : InvertibleSheaf X) : isFiniteLocallyFree X V.obj :=
  ((InvertibleSheaf.toFiniteLocallyFree X).obj V).property

theorem dual_finite :
    (functional (Q.E ⊗ L.obj)).IsFinitePresentation :=
  (row_bundle (twistedDual A B Q L) (line_bundle _) (line_bundle _)).2

variable [IsProper (X ↘ Spec (.of K))]

theorem lower_line (M N : InvertibleSheaf X) (D : ExtRow M.obj N.obj)
    (h : betti K (mk M) 1 = 0) :
    betti K (mk N) 0 ≤ Module.finrank K (Cohomology D.E 0) := by
  have : D.E.IsFinitePresentation := (row_bundle D (line_bundle M) (line_bundle N)).2
  have a := finite_cohomology_of_isProper K D.E 0
  rw [betti_mk]
  have i := @lower_zero X K _ _ D.sc D.short a (ss_of_rank M 1 h)
  exact i

theorem upper_line (M N : InvertibleSheaf X) (D : ExtRow M.obj N.obj)
    (h : betti K (mk N) 1 = 0) :
    Module.finrank K (Cohomology D.E 1) ≤ betti K (mk M) 1 := by
  have a := finite_cohomology_of_isProper K M.obj 1
  rw [betti_mk]
  have i := @upper_one X K _ _ D.sc D.short a (ss_of_rank N 1 h)
  exact i

theorem twisted_lower (h : betti K (mk B * mk L)⁻¹ 1 = 0) :
    betti K (mk A * mk L)⁻¹ 0 ≤ Module.finrank K (Cohomology (functional (Q.E ⊗ L.obj)) 0) := by
  rw [← mk_tensor,LineBundleClass.inv_mk] at h ⊢
  exact lower_line (B ⊗ L).dual (A ⊗ L).dual (twistedDual A B Q L) h

theorem twisted_upper (h : betti K (mk A * mk L)⁻¹ 1 = 0) :
    Module.finrank K (Cohomology (functional (Q.E ⊗ L.obj)) 1) ≤ betti K (mk B * mk L)⁻¹ 1 := by
  rw [← mk_tensor,LineBundleClass.inv_mk] at h ⊢
  exact upper_line (B ⊗ L).dual (A ⊗ L).dual (twistedDual A B Q L) h
end

section
/-! Paper II, Lemmas 10.2 and 10.4. A pairing nonzero on the subline. -/
variable (U C : InvertibleSheaf X) (P : ExtRow U.obj C.obj)
  (V : X.Modules) (v : isFiniteLocallyFree X V)

include v in
theorem tensor_dual_lift [Module.Finite K (Cohomology (functional (V ⊗ C.obj)) 1)]
    (gap : Module.finrank K (Cohomology (functional (V ⊗ C.obj)) 1) <
      Module.finrank K (Cohomology (functional (V ⊗ U.obj)) 0)) :
    ∃ a : P.E ⟶ functional V, P.i ≫ a ≠ 0 := by
  have : V.IsLocallyFree := v.1
  have : V.IsFinitePresentation := v.2
  have h := shortExact_map_tensorLeft V P.short
  let D : ExtRow (V ⊗ U.obj) (V ⊗ C.obj) :=
    ⟨V ⊗ P.E,V ◁ P.i,V ◁ P.p,(P.sc.map (tensorLeft V)).zero,h⟩
  have x : isFiniteLocallyFree X (V ⊗ U.obj) := (Scheme.Modules.isFiniteLocallyFree X).prop_tensor v
    ((InvertibleSheaf.toFiniteLocallyFree X).obj U).property
  have y : isFiniteLocallyFree X (V ⊗ C.obj) := (Scheme.Modules.isFiniteLocallyFree X).prop_tensor v
    ((InvertibleSheaf.toFiniteLocallyFree X).obj C).property
  have t := dual_exact D x y
  obtain ⟨f,n⟩ := lift_nonzero K t gap
  exact restriction_pairing P.i f n
end

end
end EPI.Incidence.Adjoint
