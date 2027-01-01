import EPIPaperICommonFastModelPairedSource
import EPIPaperICommonFastModelCentralStein

/-! I, §7.1. Identification of the four labelled attachments on the actual special fibre and the chart of the mark. -/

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
/-! I, §7.1. The central line inside the closed fibre with its four actual labelled attachments. -/
open ProjCoordinates (space ground)

include o l g in
theorem root_ends :
    let B := swiftStrict V t ⊔ SpecialUnion.special V t
    ∃ i : space K 1 ⟶ B.subscheme, IsClosedImmersion i ∧
      i ≫ B.subschemeι = swiftPiece a h (OldNodes.position none) ∧
      i ≫ (B.subscheme ↘ SpecOf K) = ground K 1 ∧
      ∃ q : Fin 4 → (SpecOf K ⟶ space K 1),
        (∀ u, q u ≫ i ≫ B.subschemeι = swiftPoint a h (ends u)) ∧
        (∀ u, q u ≫ ground K 1 = 𝟙 _) ∧
        Pairwise (fun u v => (q u).ker ⊔ (q v).ker = ⊤) := by
  intro B
  let u := swiftPiece a h (OldNodes.position none)
  have : IsClosedImmersion u := (SpecialUnion.embeddings a h).1 _
  have c : B = u.ker ⊓ forest a h ψ := whole g
  let i := IsClosedImmersion.lift B.subschemeι u (by
    rw [ker_subschemeι];exact c.le.trans inf_le_left)
  have e : i ≫ B.subschemeι = u := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (i ≫ B.subschemeι) := by rw [e];infer_instance
  have : IsClosedImmersion i := IsClosedImmersion.of_comp _ B.subschemeι
  let j := inclusion (show B ≤ forest a h ψ from c.le.trans inf_le_right)
  have w : i ≫ (B.subscheme ↘ SpecOf K) = ground K 1 := by
    change i ≫ B.subschemeι ≫ diskMap V t ≫ CurveEuler.fieldMap K = _
    rw [← Category.assoc,e]
    exact main_ground a h
  have z : (i ≫ B.subschemeι).ker ⊔ (j ≫ B.subschemeι).ker =
      ⨅ k, (swiftPoint a h (ends k)).ker := by
    rw [e,show j ≫ B.subschemeι = _ from inclusion_subschemeι _,ker_subschemeι]
    exact four_cut o l g
  obtain ⟨q,d,b,s,_⟩ := move_four _ _ _ _ _ z (label_ground a h)
    (fun _ _ h' => separated_marks o g (ends_injective.ne h'))
  exact ⟨i,inferInstance,e,w,q,d,fun t => by rw [← w];exact b t,s⟩
end

section
/-! I, §7.1. Identifying the two pairs for the actual long and short paths, preserving the chart at the mark. -/
open ProjCoordinates (space ground)
variable (x : MarkedFamily A a h)
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    (y : Contracted p (baseMap (swiftStrict V t) (diskMap V t)))
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
    {w : (swiftStrict V t ⊔ SpecialUnion.special V t).subscheme ⟶ Z}

include o l d r g x in
theorem paired_special (q : IsPullback k b y.base (origin K))
    (sq : IsPullback (actualSwiftScalarCentralToTotal V t) w y.c k) :
    let B := swiftStrict V t ⊔ SpecialUnion.special V t
    ∃ z : Paired w (B.subscheme ↘ SpecOf K) (ground K 1),
      z.root ≫ B.subschemeι = swiftPiece a h (OldNodes.position none) ∧
      (∀ u, z.ends u ≫ z.root ≫ B.subschemeι = swiftPoint a h (ends u)) ∧
      x.specialPoint ≫ z.root ≫ actualSwiftScalarCentralToTotal V t =
        origin K ≫ x.section₀ ∧
      z.ν ⁻¹ᵁ k ⁻¹ᵁ y.chart 0 = x.specialPoint.ker.support.compl := by
  intro B
  let c := actualSwiftScalarCentralToTotal V t
  let v := (swiftStrict V t).subschemeι
  have cv : c ≫ v = B.subschemeι := inclusion_subschemeι _
  obtain ⟨i,ci,e,t₀,α,j,sα,m⟩ := root_ends o l g
  have : IsClosedImmersion (origin K) :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  have : IsClosedImmersion k := MorphismProperty.of_isPullback q.flip inferInstance
  have := x.closed
  have u {Y : Scheme.{u}} (l' : Y ⟶ B.subscheme)
      (a₀ : forest a h ψ ≤ (l' ≫ B.subschemeι).ker) :
      ∀ x', w (l' x') ∈ k ⁻¹ᵁ y.chart 0 := by
    intro x'
    change (w ≫ k) (l' x') ∈ y.chart 0
    rw [← sq.w]
    apply y.outside.ge
    exact off_section x.section₀ v (l' ≫ c) _ (by rw [Category.assoc,cv];exact a₀)
      (forest_avoids g x) x'
  obtain ⟨z,hz,hα⟩ := pair_trees w i t₀ (by rw [e];exact whole g)
    (separated_paths o l g) (long_tree o l d r g) (short_tree o l d r g) α sα m
    (by rw [j,j,e];exact long_cut o l g) (by rw [j,j,e];exact short_cut o l g)
    ((y.affine 0).preimage k) u
  have a₀ : x.specialPoint ≫ i ≫ c = origin K ≫ x.section₀ := by
    rw [← cancel_mono v,Category.assoc,Category.assoc,cv,e,Category.assoc]
    exact x.through
  refine ⟨z,hz.symm ▸ e,by rw [hz,hα];exact j,by rw [hz];exact a₀,?_⟩
  obtain ⟨i',_,h₀,_,_,hi⟩ := root_curve x g
  have h' : i ≫ c = i' := by rw [← cancel_mono v,Category.assoc,cv,e,h₀]
  rw [Paired.ν,hz,Scheme.Hom.comp_preimage,← Scheme.Hom.comp_preimage w k,← sq.w,
    Scheme.Hom.comp_preimage,y.outside,← Scheme.Hom.comp_preimage i, h',← hi,support_comap]
  rfl
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
