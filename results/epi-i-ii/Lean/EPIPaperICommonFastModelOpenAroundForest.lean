import EPIPaperICommonFastModelForestClasses
import EPIPaperICommonFastModelLiftGenerators

/-! I, §7.3. Lift an exceptional frame by one pole twist on the original family. -/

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
/-! I, §7.2. Lift any prescribed section from the joint exceptional fibre. -/
open BiranII.NativeClosedLineDiagram
open ProjCoordinates (space ground)
variable (x : MarkedFamily A a h)
variable (j : (forest a h ψ).subscheme ⟶ (swiftStrict V t).subscheme) [IsClosedImmersion j]
  (w : j ≫ (swiftStrict V t).subschemeι = (forest a h ψ).subschemeι)

include o l d r g x w in
theorem forest_sections (B : InvertibleSheaf (swiftStrict V t).subscheme)
    (f : LineBundleClass.pullback j (LineBundleClass.mk B) = 1)
    (i : space K 1 ⟶ (swiftStrict V t).subscheme) [IsClosedImmersion i]
    (ei : i ≫ (swiftStrict V t).subschemeι = swiftPiece a h (OldNodes.position none))
    (di : let _ : (space K 1).Over (SpecOf K) := ⟨ground K 1⟩
          3 ≤ (lineOn i B).eulerDegree K) :
    Function.Surjective ((nativePushPullLineUnit j B.obj).app ⊤) := by
  let R := space K 1
  let : R.Over (SpecOf K) := ⟨ground K 1⟩
  let E : R ≅ projectiveLine K := CurveEuler.standard K
  have hE : E.hom ≫ projectiveLine K ↘ SpecOf K = R ↘ SpecOf K := CurveEuler.standard_ground K
  let : E.hom.IsOver (SpecOf K) := (Scheme.Hom.isOver_iff _).mpr hE
  let : IsProper (R ↘ SpecOf K) := ProjCoordinates.proper K 1
  let : SmoothOfRelativeDimension 1 (R ↘ SpecOf K) := ProperBridge.smooth_space K 1
  let : GeometricallyConnected (R ↘ SpecOf K) := E.geometricallyConnected_of_projectiveLine
  have u : CurveEuler.Value K (CurveEuler.O R) 1 1 :=
    (CurveEuler.reference K).move E.inv (by
      rw [← hE,← Category.assoc,Iso.inv_hom_id,Category.id_comp])
  let : Subsingleton (Cohomology (InvertibleSheaf.trivial R).obj 1) := u.vanish 1 le_rfl
  let v := (swiftStrict V t).subschemeι
  let : (swiftStrict V t).subscheme.Over (SpecOf K) :=
    ⟨v ≫ diskMap V t ≫ CurveEuler.fieldMap K⟩
  let c := actualSwiftScalarCentralToTotal V t
  obtain ⟨q,_,b,s,e⟩ := on_root o l g i ei j w
  have k : c.ker = i.ker ⊓ j.ker := by
    apply move_union v
    rw [show c ≫ v = (swiftStrict V t ⊔ SpecialUnion.special V t).subschemeι from
      inclusion_subschemeι _,ker_subschemeι,show i ≫ v = _ from ei,show j ≫ v = _ from w,
      ker_subschemeι]
    exact whole g
  refine prescribe_at_four B i j c k Module.finrank_zero_of_subsingleton q b s e di ?_
    (fun a => (x.lift_on_fast B a).2)
  rw [pullback_mk] at f
  obtain ⟨p⟩ := mk_eq_mk_iff.mp (f.trans mk_trivial.symm)
  rw [← InvertibleSheaf.pullback_obj_obj j B]
  exact cohomology_one_transfer p (forest_h_one o l d r g)
end

section
/-! I, §7.2. One explicit pole twist makes four-point interpolation possible. -/
open BiranII.NativeClosedLineDiagram
open ProjCoordinates (space ground)
variable (x : MarkedFamily A a h)
variable (j : (forest a h ψ).subscheme ⟶ (swiftStrict V t).subscheme) [IsClosedImmersion j]
  (w : j ≫ (swiftStrict V t).subschemeι = (forest a h ψ).subschemeι)

include g x in
theorem root_twist (B : LineBundleClass (swiftStrict V t).subscheme) :
    let _ : (space K 1).Over (SpecOf K) := ⟨ground K 1⟩
    ∃ (n : ℕ) (L : InvertibleSheaf (swiftStrict V t).subscheme)
      (i : space K 1 ⟶ (swiftStrict V t).subscheme),
      LineBundleClass.mk L = B * LineBundleClass.mk (poleLine x.markedCartier n) ∧
      IsClosedImmersion i ∧
      i ≫ (swiftStrict V t).subschemeι = swiftPiece a h (OldNodes.position none) ∧
      3 ≤ (lineOn i L).eulerDegree K := by
  intro br
  let : (space K 1).Over (SpecOf K) := br
  have : IsIntegral (LineScheme.line K) := LineScheme.integral K
  have : IsIntegral (space K 1) := IsIntegral.of_isIso (ProjCoordinates.canonical K)
  have : SmoothOfRelativeDimension 1 ((space K 1) ↘ SpecOf K) := ProperBridge.smooth_space K 1
  have : IsProper ((space K 1) ↘ SpecOf K) := ProjCoordinates.proper K 1
  obtain ⟨i,ci,e,_,a,b⟩ := root_curve x g
  let n := (3 - eulerDegree K (LineBundleClass.pullback i B)).toNat
  obtain ⟨L,hL⟩ := LineBundleClass.mk_surjective
    (B * LineBundleClass.mk (poleLine x.markedCartier n))
  refine ⟨n,L,i,hL,ci,e,?_⟩
  have q := pole_degree x.markedCartier n i _ a b
  rw [lineOn,← eulerDegree_mk,← pullback_mk] at q
  rw [lineOn,← eulerDegree_mk,← pullback_mk,hL,LineBundleClass.pullback_mul,
    eulerDegree_mul_of_smooth,q]
  unfold n
  omega
end

section
/-! I, §7.2. Extend a frame over a Zariski neighbourhood by a marked twist and interpolation. -/
open BiranII.NativeClosedLineDiagram
open ProjCoordinates (space ground)
variable (x : MarkedFamily A a h)
variable (j : (forest a h ψ).subscheme ⟶ (swiftStrict V t).subscheme) [IsClosedImmersion j]
  (w : j ≫ (swiftStrict V t).subschemeι = (forest a h ψ).subschemeι)

include o l d r g x w in
theorem neighbourhood_frame (B : LineBundleClass (swiftStrict V t).subscheme)
    (p : LineBundleClass.pullback j B = 1) :
    ∃ U : (swiftStrict V t).subscheme.Opens, U ≤ x.section₀.ker.support.compl ∧
      j ⁻¹ᵁ U = ⊤ ∧ LineBundleClass.pullback U.ι B = 1 := by
  let : (space K 1).Over (SpecOf K) := ⟨ground K 1⟩
  obtain ⟨n,L,i,m,ci,e,hL⟩ := root_twist g x B
  have k : LineBundleClass.pullback j (LineBundleClass.mk L) = 1 := by
    rw [m,LineBundleClass.pullback_mul,p,one_mul,pullback_mk]
    exact trivial_forest g x j w n
  have q := forest_sections o l d r g x j w L k i e hL
  have := x.closed
  have h : x.section₀.ker.comap j = ⊤ :=
    (missed_line x.markedCartier j (by rw [w,ker_subschemeι]) (forest_avoids g x)).1
  exact extend_times_trivial B L _ m j p q _ ((comap_eq_top_iff _ _).mp h)
    (fun _ _ => pole_off x.markedCartier n _)

include o l d r g x in
theorem frame_near_forest (B : LineBundleClass (swiftStrict V t).subscheme)
    (p : OnPart (swiftStrict V t).subschemeι B (forest a h ψ)) :
    ∃ U : (swiftStrict V t).subscheme.Opens, U ≤ x.section₀.ker.support.compl ∧
      (∀ z, (swiftStrict V t).subschemeι z ∈ ((forest a h ψ).support : Set (AlphaActualSecond V t)) → z ∈ U) ∧ LineBundleClass.pullback U.ι B = 1 := by
  obtain ⟨i,ci,w,_⟩ := forest_line o l d r g x 0
  obtain ⟨U,r,u,triv⟩ := neighbourhood_frame o l d r g x i w B
    (p.pull i (by rw [w,ker_subschemeι]))
  refine ⟨U,r,?_,triv⟩
  intro z e
  rw [← range_subschemeι,← w] at e
  obtain ⟨y,ey⟩ := e
  have a : i y = z := (swiftStrict V t).subschemeι.isClosedEmbedding.injective ey
  rw [← a]
  exact u.ge (Set.mem_univ y)
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
