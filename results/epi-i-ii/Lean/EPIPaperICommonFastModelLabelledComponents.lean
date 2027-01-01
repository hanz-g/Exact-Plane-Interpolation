import EPIPaperICommonThicknessRealization
import EPIPaperICommonThicknessAlongRoute

/-! I, §7.1. The original family realizes the labelled configuration, and every interior vertex is contracted. -/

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

section
/-! I, §7.1. Each one of the 22 original labels lies on the ordinary double locus, with the same uniformizer. -/
open ProjCoordinates (space ground)
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Plumbing (atBase)
open EPI.Incidence.Coble.Hypersurface (principal)

include g in
theorem actual_union :
    (swiftStrict V t).subschemeι.ker ⊔
      (Hypersurface.principal (PowerSeries.X : PowerSeries K)).comap (diskMap V t) =
      ⨅ i, actualSwiftVertexIdeal a h ψ i := by
  have : Flat (BlowCenter.family W) :=
    RadialChart.flat_surface (ProjectiveMarks.lifted a.family.changes)
  rw [ker_subschemeι,Thickness.total_time a h,
    alpha_actual_second_total_coefficient_ideal_product a h,whole g]
  exact le_antisymm
    (le_iInf ((path_cover (actualSwiftVertexIdeal a h ψ) _).mp le_rfl))
    ((path_cover (actualSwiftVertexIdeal a h ψ) _).mpr fun _ => iInf_le _ _)

include o l g in
theorem attachment_on_join (α : Marked.Label) :
    SpecialUnion.swiftJoin a h ≤ (swiftPoint a h α).ker := by
  have : IsLocallyNoetherian (Surface W) := BlowCenter.noetherian W
  have : IsClosedImmersion (centerIn V t) := alpha_actual_second_center_closed (V:=V) h
  have b : swiftBridge V t = ⨅ j, (ψ j).ker := g.swift.kernel rfl
  rw [SpecialUnion.swiftJoin,b,
    ← actual_swift_vertex_intersection_of_join o g.swift l α (.inl (oldEnd α))
      (.inr (bridgeEnd α)) (.inl ⟨rfl,rfl⟩)]
  exact sup_le_sup (iInf_le _ (OldNodes.position (oldEnd α))) (iInf_le _ (bridgeEnd α))

include o l d r g in
theorem ordinary_label (α : Marked.Label) (z : (swiftStrict V t).subscheme)
    (m : (swiftStrict V t).subschemeι z = swiftPoint a h α (closedPoint K)) :
    ∃ u v : (swiftStrict V t).subscheme.presheaf.stalk z,
      u*v = Thickness.time (baseMap (swiftStrict V t) (diskMap V t)) z ∧
      Ideal.span {u,v} = maximalIdeal _ := by
  have h₀ := support_antitone (attachment_on_join o l g α)
    ((swiftPoint a h α).range_subset_ker_support ⟨_,m.symm⟩)
  obtain ⟨u,v,m₁,m₂,_⟩ := (Thickness.simultaneous o d r g).1.equation z h₀
  exact ⟨u,v,m₁,m₂⟩
end

section
/-! I, §7.1. Use the same incidence relations on the marked surface. -/
open ProjCoordinates (space ground)
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Plumbing (atBase)
open EPI.Incidence.Coble.Hypersurface (principal)

include o l g in
theorem fibre_incidence
    (j : Vertex → (space K 1 ⟶ (swiftStrict V t).subscheme))
    (cl : ∀ u, IsClosedImmersion (j u))
    (eq : ∀ u, (j u ≫ (swiftStrict V t).subschemeι).ker = actualSwiftVertexIdeal a h ψ u) :
    EPI.FastChain.Thickness.Incidence (swiftStrict V t).subschemeι j (swiftPoint a h) := by
  refine ⟨cl,?_,separated_marks o g,?_,?_⟩
  · intro α
    have : IsClosedImmersion (OldNodes.fast V h.apart α) := (OldNodes.labelled o).1.closed α
    have : IsClosedImmersion (ModifiedCentre.seam a h) := SpecialUnion.seam_closed a h
    exact inferInstanceAs (IsClosedImmersion (OldNodes.fast V h.apart α ≫ ModifiedCentre.seam a h))
  · intro α u v m
    rw [eq,eq]
    exact actual_swift_vertex_intersection_of_join o g.swift l _ _ _ m
  intro u v m n
  rw [eq,eq]
  exact actual_swift_vertex_intersection_of_no_join o g.swift l _ _ m n
end

section
/-! I, §7.1. All actual component ideals and the 22 labels on the same ordinary regular model. -/
open ProjCoordinates (space ground)
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Plumbing (atBase)
open EPI.Incidence.Coble.Hypersurface (principal)

include o l d r g in
theorem configuration (u : space K 1 ⟶ (swiftStrict V t).subscheme) [IsClosedImmersion u]
    (hu : u ≫ (swiftStrict V t).subschemeι = swiftPiece a h (OldNodes.position none)) :
    ∃ C : Configuration (space K 1) (baseMap (swiftStrict V t) (diskMap V t)),
      C.line lineV = u ∧
      (∀ i, (C.line i ≫ (swiftStrict V t).subschemeι).ker = actualSwiftVertexIdeal a h ψ i) ∧
      (∀ α, (swiftStrict V t).subschemeι (C.cut α) = swiftPoint a h α (closedPoint K)) := by
  have c := actual_union g
  have le (v : Vertex) : (swiftStrict V t).subschemeι.ker ≤ actualSwiftVertexIdeal a h ψ v :=
    (le_sup_left.trans c.le).trans (iInf_le _ v)
  have k : (u ≫ (swiftStrict V t).subschemeι).ker = actualSwiftVertexIdeal a h ψ lineV := by
    rw [hu];rfl
  obtain ⟨j,f₀,cl,e⟩ := EPI.FastChain.Thickness.realize_lines _ le u k (by
    intro v hv
    obtain ⟨b,_⟩ := internal_line o l d r g v hv
    exact ⟨(CurveEuler.standard K) ≪≫ b.symm⟩)
  obtain ⟨C,hC,f⟩ := (fibre_incidence o l g j cl e).realize (diskMap V t)
    (c.trans (iInf_congr fun i => (e i).symm)) (ordinary_label o l d r g)
  exact ⟨C,by rw [hC,f₀],by rw [hC];exact e,f⟩
end

section
/-! I, §7.1. Each internal component in the same affine chart has constant image under the given contraction. -/
open ProjCoordinates (space ground)
variable (x : MarkedFamily A a h)
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    (y : Contracted p (baseMap (swiftStrict V t) (diskMap V t)))
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)

include g x in
theorem contracted_vertices
    {C : Configuration (space K 1) (baseMap (swiftStrict V t) (diskMap V t))}
    (e : ∀ i, (C.line i ≫ (swiftStrict V t).subschemeι).ker = actualSwiftVertexIdeal a h ψ i)
    (m : x.specialPoint ≫ ground K 1 = 𝟙 _) : C.Collapses y.c := by
  have surj : Function.Surjective (ground K 1).appTop := by
    rw [← CurveEuler.standard_ground,Scheme.Hom.comp_appTop]
    have : IsIso (CurveEuler.standard K).hom.appTop := by
      change IsIso (Scheme.Γ.map (CurveEuler.standard K).hom.op)
      infer_instance
    have := projectiveLine.isIso_appTop_over K
    exact (ConcreteCategory.bijective_of_isIso _).surjective
  intro v hv p q
  have := x.closed
  have h₀ (z : space K 1) : (C.line v ≫ y.c) z ∈ (y.chart 0) := by
    change C.line v z ∈ y.c ⁻¹ᵁ (y.chart 0)
    rw [y.outside]
    exact off_section x.section₀ (swiftStrict V t).subschemeι (C.line v)
      (actualSwiftVertexIdeal a h ψ v) (e v).ge
      (internal_avoids_mark x g v hv) z
  have n := in_affine_chart (ground K 1) surj x.specialPoint m (C.line v ≫ y.c)
    (y.affine 0) h₀
  have value (z : space K 1) := congrArg (fun k : space K 1 ⟶ y.target => k z) n
  refine (value p).trans (Eq.trans ?_ (value q).symm)
  exact congrArg (fun z => (x.specialPoint ≫ C.line v ≫ y.c) z)
    (Subsingleton.elim (ground K 1 p) (ground K 1 q))
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
