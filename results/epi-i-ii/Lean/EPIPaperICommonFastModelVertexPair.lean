import EPIPaperICommonFastModelFromPair
import EPINativeOriginalSwiftInternalVertexConormalProfile
import EPIPaperICommonChainSlotModel

/-! I, §7.2. The actual vertices on the total curve have the joint scalar and determinant degree profile. -/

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
/-! I, §7.2. Component degrees after factoring through the actual regular total curve. -/
open TauCeti.AlgebraicGeometry.Chow
variable {X Y Z : Scheme.{u}} [Z.Over (Spec (.of K))]

theorem restrict_degree {l : Z ⟶ X} {b : Y ⟶ X} {q : Z ⟶ Y}
    (w : q ≫ b = l) (T : InvertibleSheaf X) :
    ((InvertibleSheaf.pullback q).obj ((InvertibleSheaf.pullback b).obj T)).eulerDegree K =
      ((InvertibleSheaf.pullback l).obj T).eulerDegree K := by
  rw [← eulerDegree_mk,← pullback_mk,← pullback_mk,pullback_comp,w,pullback_mk,eulerDegree_mk]
end

section
/-! I, §7.2. Work on the canonical closed image of each rational vertex. -/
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

def componentDegree (X : Scheme.{u}) (b : X ⟶ SpecOf K)
    (I : X.IdealSheafData) (L : InvertibleSheaf X) :=
  let _ : I.subscheme.Over (SpecOf K) := ⟨I.subschemeι ≫ b⟩
  ((InvertibleSheaf.pullback I.subschemeι).obj L).eulerDegree K

omit [CharZero K] [IsAlgClosed K] in
theorem component_image {Y Z : Scheme.{u}} [Y.Over (SpecOf K)]
    (b : Z ⟶ SpecOf K) (u : Y ⟶ Z) [IsClosedImmersion u] (c : u ≫ b = Y ↘ SpecOf K)
    (L : InvertibleSheaf Z) :
    componentDegree Z b u.ker L = ((InvertibleSheaf.pullback u).obj L).eulerDegree K := by
  let _ : u.ker.subscheme.Over (SpecOf K) := ⟨u.ker.subschemeι ≫ b⟩
  let f : Y ≅ u.ker.subscheme := asIso u.toImage
  have r : f.hom ≫ u.ker.subschemeι = u := u.toImage_imageι
  have y : f.hom ≫ u.ker.subscheme ↘ SpecOf K = Y ↘ SpecOf K :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) r).trans c)
  unfold componentDegree
  rw [← eulerDegree_mk,← pullback_mk,← eulerDegree_pullback_of_isIso (k:=K) f.hom y,
    pullback_comp,r,pullback_mk,eulerDegree_mk]

def atVertex (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t))
    (L : InvertibleSheaf (AlphaActualSecond V t)) (B : Vertex) :=
  componentDegree _ (diskMap V t ≫ CurveEuler.fieldMap K) (actualSwiftVertexIdeal a h ψ B) L
end

section
/-! I, §7.2. Scalar degree on each actual vertex, including the full old-class correction. -/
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

/-- Values on the original exceptional vertices and the inserted bridges.
Only internal vertices are read, so the value assigned to the root is irrelevant. -/
def vertexValue (m : Ten → ℤ) : Vertex → ℤ :=
  Sum.elim (fun i => m (OldNodes.position i)) (fun _ => 0)

include o l d r g in
theorem scalar_at_vertex (D : Div) (B : Vertex) (hB : B ≠ lineV) :
    atVertex a h ψ (actualFastScalarRelativeLine a t D) B = vertexValue (oldClass D).2 B := by
  cases B with
  | inl i =>
    cases i with
    | none => exact (hB rfl).elim
    | some i =>
      let j := OldNodes.position (some i)
      let b := swiftPiece a h j
      let _ : (ProjCoordinates.space K 1).Over (SpecOf K) := ⟨ProjCoordinates.ground K 1⟩
      have : IsClosedImmersion b := (SpecialUnion.embeddings a h).1 j
      have hj : j ≠ 0 := by
        change OldNodes.position (some i) ≠ 0
        rw [OldNodes.at_later]
        exact FastCurve.index_ne i
      have hg : alphaActualSecondOldLift a h ≫ diskMap V t ≫ CurveEuler.fieldMap K =
          BlowCenter.family (specialList e) := CurveEuler.old_ground a h
      have hb : b ≫ (diskMap V t ≫ CurveEuler.fieldMap K) = ProjCoordinates.ground K 1 := by
        change swiftPiece a h j ≫ _ = _
        rw [swiftPiece,Category.assoc,hg,parametrization,ite_eq_right hj]
        rw [SpecialUnion.direction,MarkLine.directionMap,Category.assoc,MarkLine.ground]
      refine (component_image _ b hb (actualFastScalarRelativeLine a t D)).trans
        ((actual_fast_scalar_old_exceptional_degree a h D j hj).trans ?_)
      change D.2 j - 2*Kdot D = (oldClass D).2 j
      simp [oldClass,canonical,sub_eq_add_neg]
  | inr j =>
    let _ : (FiberEquation.center V).subscheme.Over (SpecOf K) := ⟨SmoothFiber.centerMap V⟩
    have : IsLocallyNoetherian (Surface W) := BlowCenter.noetherian W
    have : IsClosedImmersion (centerIn V t) := alpha_actual_second_center_closed (V:=V) h
    have : IsClosedImmersion (ψ j) := g.swift.closed j
    have hb : ψ j ≫ (diskMap V t ≫ CurveEuler.fieldMap K) = SmoothFiber.centerMap V := by
      change ψ j ≫ (diskMap V t ≫ CurveEuler.fieldMap K) =
        (FiberEquation.center V).subschemeι ≫ BlowCenter.family (specialList e)
      rw [diskMap,← Category.assoc,← Category.assoc,g.swift.above j,centerIn,
        Category.assoc _ t (BlowCenter.family W),h.square.w,Category.assoc,
        Category.assoc,CurveEuler.closed_base,Category.comp_id]
    exact (component_image _ (ψ j) hb (actualFastScalarRelativeLine a t D)).trans
      (actual_fast_scalar_bridge_degree o l d r g D j)
end

section
/-! I, §7.2. Joint degree profile of the scalar line and conormal on the actual total model. -/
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

include o l d r g in
theorem vertex_pair (D : Div) (B : Vertex) (hB : B ≠ lineV) :
    (atVertex a h ψ (actualFastScalarRelativeLine a t D) B,
      atVertex a h ψ (actual_swift_strict_cartier a h).toInvertibleSheaf B) =
    (vertexValue (oldClass D).2 B,vertexValue (fun _ => 1) B) := by
  refine Prod.ext (scalar_at_vertex o l d r g D B hB) ?_
  obtain ⟨_,x⟩ := actual_swift_internal_vertex_conormal_profile o l d r g B hB
  exact x

include o l d r g in
theorem total_degrees (D : Div) (B : Vertex) (hB : B ≠ lineV) :
    let J := actualSwiftVertexIdeal a h ψ B
    let _ : J.subscheme.Over (SpecOf K) :=
      ⟨J.subschemeι ≫ diskMap V t ≫ CurveEuler.fieldMap K⟩
    ∃ (u : J.subscheme ⟶ (swiftStrict V t).subscheme),
      u ≫ (swiftStrict V t).subschemeι = J.subschemeι ∧
      IsClosedImmersion u ∧
      (((InvertibleSheaf.pullback u).obj (actualOriginalSwiftScalarBundle a t D)).eulerDegree K,
        ((InvertibleSheaf.pullback u).obj (actual_swift_model_conormal a h)).eulerDegree K) =
      (vertexValue (oldClass D).2 B,vertexValue (fun _ => 1) B) := by
  intro J overJ
  let _ : J.subscheme.Over (SpecOf K) := overJ
  have k : (swiftStrict V t).subschemeι.ker ≤ J.subschemeι.ker := by
    rw [ker_subschemeι,ker_subschemeι]
    refine le_sup_left.trans (g.fast_union.le.trans ?_)
    cases B with
    | inl i => exact inf_le_left.trans (iInf_le _ (OldNodes.position i))
    | inr i => exact inf_le_right.trans (iInf_le _ i)
  let u := IsClosedImmersion.lift (swiftStrict V t).subschemeι J.subschemeι k
  have e : u ≫ (swiftStrict V t).subschemeι = J.subschemeι := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (u ≫ (swiftStrict V t).subschemeι) := by rw [e];infer_instance
  refine ⟨u,e,IsClosedImmersion.of_comp u (swiftStrict V t).subschemeι,?_⟩
  exact (congrArg₂ Prod.mk (restrict_degree e (actualFastScalarRelativeLine a t D))
    (restrict_degree e (actual_swift_strict_cartier a h).toInvertibleSheaf)).trans
    (vertex_pair o l d r g D B hB)
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
