import EPIPaperICommonAdjointRetract094
import EPIConormalExtensionClass
import EPIPaperICommonMotionDualExact094

/-! II 10.2 and 10.4. Two nonsplit rows have no common line factor. -/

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

section
/-! Paper II, Lemmas 10.2 and 10.4. Realize a nonzero first class by a nonsplit extension of prescribed lines. -/
variable (A B : InvertibleSheaf X)

def NonSplit {V U : X.Modules} (P : ExtRow V U) : Prop :=
  ¬ ∃ r : P.E ⟶ V, P.i ≫ r = 𝟙 _

theorem nonsplit_row (h : betti K (mk A * (mk B)⁻¹) 1 ≠ 0) :
    ∃ P : ExtRow A.obj B.obj, NonSplit P := by
  let F := B.tensorRightDualEquivalence
  let s := LineExtension.trivialization B
  let m : (A.tensorProduct B.dual).obj ≅ F.functor.obj A.obj :=
    A.tensorProductObjIso B.dual
  rw [LineBundleClass.inv_mk,← LineBundleClass.mk_tensorProduct,betti_mk] at h
  have : Nontrivial (Cohomology (A.tensorProduct B.dual).obj 1) :=
    not_subsingleton_iff_nontrivial.mp fun t => h Module.finrank_zero_of_subsingleton
  obtain ⟨x,hx⟩ := exists_ne (0 : Cohomology (A.tensorProduct B.dual).obj 1)
  let e := cohomologyAddEquivOfIso m 1
  obtain ⟨P,hP⟩ := EPI.ExtRow.onto (F:=F) (B:=B.obj) s A.obj (e x)
  refine ⟨P,?_⟩
  rintro ⟨r,hr⟩
  let a := ShortComplex.Splitting.ofExactOfRetraction P.sc P.short.exact r hr P.short.epi_g
  have z := (P.boundary_zero_iff (F:=F) s).mpr ⟨a.s,a.s_g⟩
  exact hx (e.injective (hP.symm.trans (z.trans (map_zero e).symm)))
end

section
/-! Paper II, Lemmas 10.2 and 10.4. Transpose a line image without choosing a splitting. -/
open MonoidalClosed EPI.Incidence.PlaneMotion
open EPI.Incidence.NormalDirections.Tangent

variable {V U : X.Modules} (D : ExtRow V U)
  (h : isFiniteLocallyFree X V) (k : isFiniteLocallyFree X U)

include h k in
theorem row_bundle : isFiniteLocallyFree X D.E :=
  (Scheme.Modules.isFiniteLocallyFree X).prop_X₂_of_shortExact D.short h k

include h k in
theorem dual_exact : (ShortComplex.mk _ _ (pre_zero D)).ShortExact := by
  let B : FiniteLocallyFreeSheaf X := ⟨U,k⟩
  have : V.IsFinitePresentation := h.2
  have : D.E.IsFinitePresentation := (row_bundle D h k).2
  have : ∀ x : X, Module.Projective (X.presheaf.stalk x) (U.presheaf.stalk x) :=
    fun x => by
      have : Module.Free (X.presheaf.stalk x) (U.presheaf.stalk x) := B.free_stalk x
      infer_instance
  exact dual_row D

def dualLineRow (A B : InvertibleSheaf X) (P : ExtRow A.obj B.obj) :
    ExtRow B.dual.obj A.dual.obj :=
  ⟨functional P.E,transposeMap P.p,transposeMap P.i,pre_zero P,
    dual_exact P ((InvertibleSheaf.toFiniteLocallyFree X).obj A).property
      ((InvertibleSheaf.toFiniteLocallyFree X).obj B).property⟩

theorem exchange_map {M N R : X.Modules} (i : M ⟶ N) (g : R ⟶ functional N)
    (n : g ≫ transposeMap i ≠ 0) :
    ∃ f : N ⟶ functional R, i ≫ f ≠ 0 := by
  refine ⟨curry ((β_ R N).hom ≫ uncurry g),fun e => n ?_⟩
  rw [← curry_natural_left,← Category.assoc,BraidedCategory.braiding_naturality_right,
    Category.assoc] at e
  apply uncurry_injective
  unfold transposeMap
  rw [uncurry_pre_app]
  have t := congrArg uncurry e
  rw [uncurry_curry] at t
  apply (cancel_epi (β_ R M).hom).mp
  exact t.trans (by simp [uncurry_eq])
end

section
/-! Paper II, Lemmas 10.2 and 10.4. The incompatible small images of two nonsplit rows. -/
open MonoidalClosed EPI.Incidence.PlaneMotion
open EPI.Incidence.NormalDirections.Tangent

variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {W : LineBundleClass X} (H : Polarization K W)
  (U C A B : InvertibleSheaf X) (P : ExtRow U.obj C.obj) (Q : ExtRow A.obj B.obj)
  (hU : mk U = 1) (hB : (mk B)⁻¹ = W) (hC : mk B * (mk A)⁻¹ = mk C)
  (nef : ∀ a : Additive (LineBundleClass X), a ∈ X.effectiveClasses →
    0 ≤ classIntersectionNumber K X a.toMul (mk C))
  (big : 0 < classIntersectionNumber K X (mk C) (mk C))

include d H hU hB hC nef big in
/-- A rank-one factorization is impossible. The two zero divisors
sum to the adjoint class, so one has at most half the permitted degree. -/
theorem no_line_bridge (p : NonSplit P) (q : NonSplit Q) (L : InvertibleSheaf X)
    (f : P.E ⟶ L.obj) (g : L.obj ⟶ (dualLineRow A B Q).E)
    (nf : P.i ≫ f ≠ 0) (ng : g ≫ (dualLineRow A B Q).p ≠ 0) : False := by
  obtain ⟨t,nt⟩ := exchange_map Q.i g ng
  have e : H.deg (Additive.ofMul (mk U)) = 0 := by
    rw [hU]
    exact map_zero H.deg
  have a : H.deg (Additive.ofMul (mk B)) - H.deg (Additive.ofMul (mk A)) =
      H.deg (Additive.ofMul (mk C)) := by
    rw [← map_sub,← hC]
    rfl
  have b : 0 < H.deg (Additive.ofMul (mk B)) := by
    have r : H.deg (Additive.ofMul (mk B)⁻¹) < 0 := by rw [hB]; exact H.negative
    change H.deg (-Additive.ofMul (mk B)) < 0 at r
    rw [map_neg] at r
    omega
  by_cases low : 2 * H.deg (Additive.ofMul (mk L)) ≤ H.deg (Additive.ofMul (mk C))
  · apply p
    exact small_retract d H U C P (by simpa only [hU,inv_one,mul_one] using nef)
      (by simpa only [hU,inv_one,mul_one] using big) L f nf (by omega)
  · apply q
    apply small_retract d H A B Q (by rwa [hC]) (by rwa [hC]) L.dual t nt
    rw [← LineBundleClass.inv_mk]
    change 2 * (H.deg (-Additive.ofMul (mk L)) - _) ≤ _
    rw [map_neg]
    omega
end

end
end EPI.Incidence.Adjoint
