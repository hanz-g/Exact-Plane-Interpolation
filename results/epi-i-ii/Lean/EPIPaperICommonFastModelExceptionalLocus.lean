import EPIPaperICommonFastModelFourEnds
import BiranIINativeCohomologyFiniteProduct
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic

/-! I, §7.1. A single trivialization and no H¹ obstruction on the actual exceptional locus, including all its junctions. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]

section
/-! I, §7.1. Disjointness from each vertex implies disjointness from the scheme-theoretic union. -/
variable {X Y : Scheme.{u}} {σ : X ⟶ Y} {I J : Y.IdealSheafData}

theorem miss_both (u : I.comap σ = ⊤) (v : J.comap σ = ⊤) : (I ⊓ J).comap σ = ⊤ := by
  have l : I * J ≤ I ⊓ J := fun U => Ideal.mul_le_inf
  apply top_unique
  refine le_trans ?_ (comap_mono σ l)
  change ⊤ ≤ (I * J).comap σ
  rw [comap_mul,u,v,← one_eq_top,one_mul]

theorem miss_path {f : ℕ → Y.IdealSheafData} {n : ℕ}
    (v : ∀ i ≤ n, (f i).comap σ = ⊤) : (path f n).comap σ = ⊤ := by
  induction n with
  | zero => exact v 0 le_rfl
  | succ n ih => exact miss_both (ih (fun i a => v i (by omega))) (v _ le_rfl)
end

section
/-! I, §7.1. The pole divisor is disjoint from the exceptional union. One trivialization works across its seams. -/
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open ModifiedCentre (gentleStrict swiftStrict actual_swift_strict_cartier actual_swift_model_conormal)
open Thickness (diskMap baseMap)
open ActualSecondGeometry TwoWeights TwoWeights.Applications
open EPIOneMarkedRees Hartogs
attribute [local instance] overClosed Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    {μ : Geometric K} {V : Cover T (μ • s)}
    {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ Surface W}
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    {A : MarkedRows v f s}
open SpecialUnion (swiftPiece)
open ModifiedCentre (Old)
open CenterMeet
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K}
open SpecialUnion (special swiftBridge)
open EPI.FastChain.LineCover (origin)
open IsLocalRing
variable {σ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme}
open FastContacts RulingPoint TauCeti.AlgebraicGeometry.Chow
open EPI.Mixed EPI.Elliptic
open EPI.FastChain (bigLoop smallLoop stretch along across dot)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)}
    {θ : (FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t}
open SpecialUnion (parametrization)
variable (o : Old a h) (l : LabelFrame.Atlas V) (d : ModifiedFamily.Simultaneous a h)
  (r : CurveField.Rational V) (g : Diagram a h ψ θ)
attribute [local instance] CurveEuler.groundOver
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

variable (x : MarkedFamily A a h)

abbrev forest (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)) :=
  longPath a h ψ ⊓ shortPath a h ψ

include x g in
theorem forest_avoids :
    (forest a h ψ).comap (x.section₀ ≫ (swiftStrict V t).subschemeι) = ⊤ := by
  apply miss_both
  · apply miss_path
      (f:=fun i => actualSwiftVertexIdeal a h ψ (longVertices (actualSwiftLongInternalOrder i)))
      (n:=14)
    intro i _
    exact internal_avoids_mark x g _ (vertices_simple.1.ne
      (show actualSwiftLongInternalOrder i ≠ 0 from
        Fin.ne_of_val_ne (by change min (i+1) 15 ≠ 0;omega)))
  apply miss_path
    (f:=fun i => actualSwiftVertexIdeal a h ψ (shortVertices (actualSwiftShortInternalOrder i)))
    (n:=4)
  intro i _
  exact internal_avoids_mark x g _ (vertices_simple.2.1.ne
    (show actualSwiftShortInternalOrder i ≠ 0 from
      Fin.ne_of_val_ne (by change min (i+1) 5 ≠ 0;omega)))

include x g in
theorem trivial_forest (i : (forest a h ψ).subscheme ⟶ (swiftStrict V t).subscheme)
    (e : i ≫ (swiftStrict V t).subschemeι = (forest a h ψ).subschemeι) (n : ℕ) :
    LineBundleClass.mk (lineOn i (poleLine x.markedCartier n)) = 1 := by
  have := x.closed
  have : IsClosedImmersion (i ≫ (swiftStrict V t).subschemeι) := by rw [e];infer_instance
  have p := (missed_line x.markedCartier i (by rw [e,ker_subschemeι]) (forest_avoids g x)).2
  rw [pole_restriction,p,one_pow]
end

section
/-! I, §7.1. Cohomology on the disjoint exceptional locus by the closed Chinese remainder isomorphism. -/
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeCohomologyFiniteProduct
open BiranII.NativeLocalClosedMarkedHigherCohomology EPI.ActualOpenDualFrame
open CategoryTheory.Limits
variable {X : Scheme.{u}} {I J : X.IdealSheafData}

theorem pushed_trivial_h_one (I : X.IdealSheafData) :
    Subsingleton (Cohomology (nativePushPullLine I.subschemeι (InvertibleSheaf.trivial X).obj) 1) ↔
      Subsingleton (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) := by
  let M := (Scheme.Modules.pullback I.subschemeι).obj (InvertibleSheaf.trivial X).obj
  let e : Cohomology (nativePushPullLine I.subschemeι (InvertibleSheaf.trivial X).obj) 1 ≃+
      Cohomology M 1 := (cohomologyPushforwardIso I.subschemeι M 1).addCommGroupIsoToAddEquiv
  refine Iff.trans ?_ (Scheme.Modules.subsingleton_cohomology_congr
    (InvertibleSheaf.pullbackTrivialObjIso I.subschemeι) 1)
  exact ⟨fun h => e.symm.injective.subsingleton,fun h => e.injective.subsingleton⟩

theorem disjoint_h_one (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (p : I ⊔ J = ⊤)
    (a : Subsingleton (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1))
    (b : Subsingleton (Cohomology (InvertibleSheaf.trivial J.subscheme).obj 1)) :
    Subsingleton (Cohomology (InvertibleSheaf.trivial (I ⊓ J).subscheme).obj 1) := by
  let f : Bool → X.IdealSheafData := fun y => if y then I else J
  have h : I ⊓ J = ⨅ i, f i := by
    refine le_antisymm (le_iInf ?_) (le_inf (iInf_le f true) (iInf_le f false))
    intro j
    cases j
    · exact inf_le_right
    exact inf_le_left
  have q : Pairwise (fun i j => f i ⊔ f j = ⊤) := by
    intro i j w
    cases i <;> cases j
    · exact (w rfl).elim
    · exact (sup_comm J I).trans p
    · exact p
    exact (w rfl).elim
  let M := (InvertibleSheaf.trivial X).obj
  have m : HasNativeCofinalFrames M := by
    intro U x hx
    obtain ⟨V,_,hxV,hVU,hV⟩ := Scheme.Modules.exists_isAffineOpen_mem_trivialization_le M hx
    exact ⟨V,hVU,hxV,hV⟩
  obtain ⟨e,_⟩ := actual_native_disjoint_closed_line_product_iso _ f h
    (fun i => h.le.trans (iInf_le f i)) q M m
  let F := fun i => nativePushPullLine (f i).subschemeι M
  have t (i : Bool) : Subsingleton (Cohomology (F i) 1) := by
    cases i
    · exact (pushed_trivial_h_one J).mpr b
    · exact (pushed_trivial_h_one I).mpr a
  exact (pushed_trivial_h_one _).mp (cohomology_one_transfer e
    ⟨fun x y => (nativeCohomologyFiniteProductLinearEquiv K F 1).injective
      (funext fun i => (t i).elim _ _)⟩)
end

section
/-! I, §7.1. The entire exceptional locus has no obstruction for the nth pole line on the total family. -/
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open ModifiedCentre (gentleStrict swiftStrict actual_swift_strict_cartier actual_swift_model_conormal)
open Thickness (diskMap baseMap)
open ActualSecondGeometry TwoWeights TwoWeights.Applications
open EPIOneMarkedRees Hartogs
attribute [local instance] overClosed Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    {μ : Geometric K} {V : Cover T (μ • s)}
    {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ Surface W}
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    {A : MarkedRows v f s}
open SpecialUnion (swiftPiece)
open ModifiedCentre (Old)
open CenterMeet
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K}
open SpecialUnion (special swiftBridge)
open EPI.FastChain.LineCover (origin)
open IsLocalRing
variable {σ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme}
open FastContacts RulingPoint TauCeti.AlgebraicGeometry.Chow
open EPI.Mixed EPI.Elliptic
open EPI.FastChain (bigLoop smallLoop stretch along across dot)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)}
    {θ : (FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t}
open SpecialUnion (parametrization)
variable (o : Old a h) (l : LabelFrame.Atlas V) (d : ModifiedFamily.Simultaneous a h)
  (r : CurveField.Rational V) (g : Diagram a h ψ θ)
attribute [local instance] CurveEuler.groundOver
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

variable (x : MarkedFamily A a h)

include o l d r g in
theorem forest_h_one :
    Subsingleton (Cohomology (InvertibleSheaf.trivial (forest a h ψ).subscheme).obj 1) := by
  obtain ⟨a₀,b₀⟩ := exceptional_h_one o l d r g
  exact disjoint_h_one K (separated_paths o l g) a₀ b₀

include o l d r g x in
theorem forest_line (n : ℕ) :
    ∃ i : (forest a h ψ).subscheme ⟶ (swiftStrict V t).subscheme,
      IsClosedImmersion i ∧ i ≫ (swiftStrict V t).subschemeι = (forest a h ψ).subschemeι ∧
      Subsingleton (Cohomology
        ((Scheme.Modules.pullback i).obj (poleLine x.markedCartier n).obj) 1) := by
  let j := (swiftStrict V t).subschemeι
  let b := (forest a h ψ).subschemeι
  have w : j.ker ≤ b.ker := by
    rw [ker_subschemeι,ker_subschemeι]
    exact le_sup_left.trans ((whole g).le.trans inf_le_right)
  let i := IsClosedImmersion.lift j b w
  have e : i ≫ j = b := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (i ≫ j) := by rw [e];infer_instance
  refine ⟨i,IsClosedImmersion.of_comp i j,e,?_⟩
  obtain ⟨p⟩ := mk_eq_mk_iff.mp ((trivial_forest g x i e n).trans mk_trivial.symm)
  rw [← InvertibleSheaf.pullback_obj_obj i (poleLine x.markedCartier n)]
  exact cohomology_one_transfer p (forest_h_one o l d r g)
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
