import EPIPaperICommonFastModelUnionDescent
import EPIPaperIActualThicknessParameterProductFrame

/-! I, §7.1. On the original fast family all n ≥ 3 pole sections lift and both H¹ groups vanish. -/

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
/-! I, §7.1. Four disjoint points on the normalization, read in the original orientation. -/
open ProjCoordinates (space ground)
open ModifiedCentre (seam)
variable (x : MarkedFamily A a h)

theorem label_ground (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) (i : Fin 4) :
    swiftPoint a h (ends i) ≫ diskMap V t ≫ CurveEuler.fieldMap K = 𝟙 _ := by
  have u : seam a h ≫ (diskMap V t ≫ CurveEuler.fieldMap K) = OldNodes.ground V := by
    rw [ModifiedCentre.seam,Category.assoc]
    exact congrArg (fun m => (FiberEquation.center V).subschemeι ≫ m)
      (CurveEuler.old_ground a h)
  change (OldNodes.fast V h.apart (ends i) ≫ seam a h) ≫ (diskMap V t ≫ CurveEuler.fieldMap K) = _
  rw [Category.assoc,u]
  exact (OldNodes.fast_cut V h.apart).ground _

include o l g in
theorem on_root (i : space K 1 ⟶ (swiftStrict V t).subscheme) [IsClosedImmersion i]
    (e : i ≫ (swiftStrict V t).subschemeι = swiftPiece a h (OldNodes.position none))
    (j : (forest a h ψ).subscheme ⟶ (swiftStrict V t).subscheme)
    (w : j ≫ (swiftStrict V t).subschemeι = (forest a h ψ).subschemeι) :
    ∃ q : Fin 4 → (SpecOf K ⟶ space K 1),
      (∀ u, q u ≫ swiftPiece a h (OldNodes.position none) = swiftPoint a h (ends u)) ∧
      (∀ u, q u ≫ ground K 1 = 𝟙 _) ∧
      Pairwise (fun u v => (q u).ker ⊔ (q v).ker = ⊤) ∧
      j.ker.comap i = ⨅ u, (q u).ker := by
  have d : (i ≫ (swiftStrict V t).subschemeι).ker ⊔ (j ≫ (swiftStrict V t).subschemeι).ker =
      ⨅ u, (swiftPoint a h (ends u)).ker := by
    rw [e,w,ker_subschemeι]
    exact four_cut o l g
  obtain ⟨q,p,_,f,k⟩ := move_four _ _ _ _ _ d (label_ground a h)
    (fun _ _ r => separated_marks o g (ends_injective.ne r))
  rw [e] at p
  refine ⟨q,p,?_,f,k⟩
  intro u
  rw [← main_ground a h,← Category.assoc,p]
  exact label_ground a h u
end

section
/-! I, §7.1. Vanishing for O(nP), n ≥ 3, on the full original fast fibre. -/
open ProjCoordinates (space ground)
open ModifiedCentre (seam)
variable (x : MarkedFamily A a h)

include o l d r g x in
theorem closed_h_one (n : ℕ) (hn : 3 ≤ n) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (actualSwiftScalarCentralToTotal V t)).obj
      (poleLine x.markedCartier n).obj) 1) := by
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
  obtain ⟨i,ci,ei,di⟩ := (pole_profile x g n).1
  obtain ⟨j,cj,ej,dj⟩ := forest_line o l d r g x n
  obtain ⟨q,_,b,s,w⟩ := on_root o l g i ei j ej
  have k : c.ker = i.ker ⊓ j.ker := by
    apply move_union v
    rw [show c ≫ v = (swiftStrict V t ⊔ SpecialUnion.special V t).subschemeι from
      inclusion_subschemeι _,ker_subschemeι,show i ≫ v = _ from ei,show j ≫ v = _ from ej,
      ker_subschemeι]
    exact whole g
  exact union_at_four (poleLine x.markedCartier n) i j c k
    Module.finrank_zero_of_subsingleton q b s w (by rw [di];omega) dj
end

section
/-! I, §7.1. Every nth pole section on the original fast fibre lifts over the base, for all n ≥ 3. -/
open BiranII.NativeClosedLineDiagram EPI.NativeProperPrincipalClosedLineLift
open Scheme.Modules
variable (x : MarkedFamily A a h)

theorem MarkedFamily.lift_on_fast (x : MarkedFamily A a h)
    (L : InvertibleSheaf (swiftStrict V t).subscheme)
    (z : Subsingleton (Cohomology
      ((Scheme.Modules.pullback (actualSwiftScalarCentralToTotal V t)).obj L.obj) 1)) :
    Subsingleton (Cohomology L.obj 1) ∧
      Function.Surjective ((nativePushPullLineUnit (actualSwiftScalarCentralToTotal V t)
        L.obj).app ⊤) := by
  let Q := swiftStrict V t
  let q := Q.subschemeι
  let j := actualSwiftScalarCentralToTotal V t
  let : Q.subscheme.Over (SpecOf (PowerSeries K)) := ⟨baseMap Q (diskMap V t)⟩
  let : IsProper (Q.subscheme ↘ SpecOf (PowerSeries K)) := x.smoothing.family.proper
  have k : j.ker = (SpecialUnion.oldIdeal a h).comap q *
      (alphaActualSecondExceptionalIdeal V t).comap q := by
    have e : Q.comap q = ⊥ :=
      (Q.le_ker_iff_comap_eq_bot q).mp Q.ker_subschemeι.ge
    rw [show j.ker = (Q ⊔ SpecialUnion.special V t).comap q from ker_inclusion le_sup_left,
      comap_sup,e,bot_sup_eq,x.smoothing.central.symm.trans x.smoothing.family.divisor,comap_mul]
  have p : ∃ e : SheafOfModules.unit Q.subscheme.ringCatSheaf ≅ j.ker.sheaf,
      e.hom ≫ j.ker.sheafι = globalSectionsSmul (SheafOfModules.unit Q.subscheme.ringCatSheaf)
        (baseRingToGlobalSections (PowerSeries K) Q.subscheme PowerSeries.X) := by
    rw [k]
    exact x.smoothing.family.actual_parameter_product_frame
  obtain ⟨e,t₀⟩ := p
  have m : (PowerSeries.X : PowerSeries K) ∈ Ring.jacobson (PowerSeries K) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal,PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨u,v⟩ := actual_native_proper_principal_closed_line_lift (PowerSeries K)
    PowerSeries.X m j.ker e t₀ L ((image_vanishing j rfl L.obj).mpr z)
  exact ⟨u,unit_change (ker_subschemeι _) L.obj v⟩

include o l d r g x in
theorem lift_poles (n : ℕ) (hn : 3 ≤ n) :
    Subsingleton (Cohomology (poleLine x.markedCartier n).obj 1) ∧
      Function.Surjective ((nativePushPullLineUnit (actualSwiftScalarCentralToTotal V t)
        (poleLine x.markedCartier n).obj).app ⊤) :=
  x.lift_on_fast _ (closed_h_one o l d r g x n hn)
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
