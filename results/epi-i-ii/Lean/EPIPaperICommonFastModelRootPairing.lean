import EPIPaperICommonFastModelHorizontalOrders
import EPINativeOriginalSwiftCentralLineConormalDegree

/-! I, §7.2. The actual intersection numbers on the normalization after descent. -/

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
/-! I, §7.2. Evaluate the strict coordinate line by its actual signed class. -/
open ProjCoordinates (space ground)
open Cusp (systemClass fast)
open ModifiedCentre (actual_original_old_strict_coordinate_line_signed_class
    actual_swift_central_line_conormal_degree)
open BlowCenter (family)
open BlowBase (central)
open EPI.Incidence.Coble.PlaneOverlap

omit [IsAlgClosed K] in
include a h in
/-- Restrict any signed divisor to the old strict coordinate line.
The embedding and the ground map are the ones used for the original
central component. -/
theorem root_intersection (D : Div) :
    let _ : (space K 1).Over (SpecOf K) := ⟨ground K 1⟩
    eulerDegree K (LineBundleClass.pullback (StrictLine.lifted h.apart)
      (Lattice.signed (sites_injective e) D)) = pair (systemClass 1 1 0) D := by
  let P := space K 1
  let I := FiberEquation.oldLine e
  let i := StrictLine.lifted h.apart
  let L : LineBundleClass (central e) := Lattice.signed (sites_injective e) D
  intro p
  let : P.Over (SpecOf K) := p
  let : I.subscheme.Over (SpecOf K) := ⟨I.subschemeι ≫ BlowCenter.family (specialList e)⟩
  have : IsClosedImmersion i := StrictLine.lifted_closed h.apart
  have f : I.subschemeι.ker = i.ker :=
    I.ker_subschemeι.trans (StrictLine.lifted_kernel h.apart).symm
  let j := IsClosedImmersion.lift I.subschemeι i f.le
  have : IsIso j := IsClosedImmersion.isIso_lift _ _ f
  have w : j ≫ I.subschemeι = i := IsClosedImmersion.lift_fac _ _ _
  have g : j ≫ I.subscheme ↘ SpecOf K = P ↘ SpecOf K :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ BlowCenter.family (specialList e)) w).trans
      (StrictLine.lifted_ground h.apart))
  have : IsIntegral P := IsIntegral.of_isIso (CurveEuler.standard K).inv
  have : IsIntegral I.subscheme := IsIntegral.of_isIso j
  have : (central e).IsProjectiveOver K := CentreCohomology.projective (specialList e)
  have hI : I.IsEffectiveCartier := a.central.line
  have v := classIntersectionNumber_inv_mk_toInvertibleSheaf K I hI
    (hI.topologicalKrullDim_subscheme_le (d:=1) (CentreCohomology.dimension h.apart).le) L
  change classIntersectionNumber K (central e) (LineBundleClass.mk a.central.line.toInvertibleSheaf)⁻¹ L =
    eulerDegree K (LineBundleClass.pullback I.subschemeι L) at v
  have hv : (LineBundleClass.mk a.central.line.toInvertibleSheaf)⁻¹ =
      Lattice.signed (sites_injective e) (systemClass 1 1 0) :=
    (congrArg (·⁻¹) ((actual_original_old_strict_coordinate_line_signed_class a h).trans
      (Lattice.signed_neg _ _))).trans (inv_inv _)
  rw [hv] at v
  change eulerDegree K (LineBundleClass.pullback i L) = _
  rw [← w,← LineBundleClass.pullback_comp,eulerDegree_pullback_of_isIso (k:=K) j g,← v]
  exact Lattice.signed_intersection _ _ _
end

section
/-! I, §7.2. The central component of the actual scalar line. -/
open ProjCoordinates (space ground)
open Cusp (systemClass fast)
open ModifiedCentre (actual_original_old_strict_coordinate_line_signed_class
    actual_swift_central_line_conormal_degree)
open BlowCenter (family)
open BlowBase (central)
open EPI.Incidence.Coble.PlaneOverlap

theorem scalar_root (D : Div) :
    let _ : (space K 1).Over (SpecOf K) := ⟨ground K 1⟩
    (lineOn (swiftPiece a h 0) (actualFastScalarRelativeLine a t D)).eulerDegree K =
      pair (systemClass 1 1 0) (oldClass D) := by
  intro p
  rw [lineOn,← eulerDegree_mk,← pullback_mk,swiftPiece,← LineBundleClass.pullback_comp,
    actual_fast_scalar_relative_old_class a h,parametrization,ite_eq_left rfl]
  exact root_intersection (a:=a) (h:=h) _
end

section
/-! I, §7.2. The root in the normalization has the prescribed ground map, independent of the choice of parameter. -/
open ProjCoordinates (space ground)
variable {x : MarkedFamily A a h}
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    {y : Contracted p (baseMap (swiftStrict V t) (diskMap V t))}
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)
variable [IsSeparated b] [IsClosedImmersion k]
    [IsLocallyNoetherian y.target]
variable {u : OriginalFrame x y ψ k b} {s₀ : OriginalNodes x y u} {G : Graphs s₀}
open Cusp (systemClass fast)
open ModifiedCentre (actual_swift_central_line_conormal_degree)

omit [IsSeparated b] [IsClosedImmersion k] [IsLocallyNoetherian y.target] in
theorem OriginalFrame.over_root (q : IsPullback k b y.base (origin K)) :
    (u.C.line lineV ≫ (swiftStrict V t).subschemeι) ≫ diskMap V t ≫ CurveEuler.fieldMap K =
      ground K 1 := by
  have f : origin K ≫ CurveEuler.fieldMap K = 𝟙 _ := CurveEuler.closed_base K
  rw [Category.assoc,← Category.assoc (swiftStrict V t).subschemeι]
  change u.C.line lineV ≫ baseMap (swiftStrict V t) (diskMap V t) ≫ CurveEuler.fieldMap K = _
  refine (congrArg (fun t => u.C.line lineV ≫ t ≫ CurveEuler.fieldMap K) y.over.symm).trans ?_
  rw [← Category.assoc,← Category.assoc,u.model.root,Category.assoc u.D.ν k y.base,q.w,
    Category.assoc,Category.assoc,f,Category.comp_id,u.D.base]

omit [IsSeparated b] [IsClosedImmersion k] [IsLocallyNoetherian y.target] in
theorem OriginalFrame.component (q : IsPullback k b y.base (origin K))
    (N : InvertibleSheaf (AlphaActualSecond V t)) :
    let _ : (space K 1).Over (SpecOf K) := ⟨ground K 1⟩
    (lineOn (u.C.line lineV) (lineOn (swiftStrict V t).subschemeι N)).eulerDegree K =
      (lineOn (swiftPiece a h 0) N).eulerDegree K := by
  intro p
  have := u.C.closed lineV
  have e : (u.C.line lineV ≫ (swiftStrict V t).subschemeι).ker =
      (swiftPiece a h 0).ker := by
    rw [u.images]
    change (swiftPiece a h (OldNodes.position none)).ker = _
    rw [OldNodes.at_first]
  have c := (SpecialUnion.embeddings a h).1 0
  have z := component_image _ _ (u.over_root q) N
  rw [e,component_image _ _ (show swiftPiece a h 0 ≫ diskMap V t ≫ CurveEuler.fieldMap K =
    ground K 1 from by simpa only [OldNodes.at_first] using main_ground a h) N] at z
  rw [lineOn,lineOn,← eulerDegree_mk,← pullback_mk,← pullback_mk,
    LineBundleClass.pullback_comp,pullback_mk,eulerDegree_mk]
  exact z.symm
end

section
/-! I, §7.2. The descended scalar and determinant on the actual normalization. -/
variable {o l d r g}
open ProjCoordinates (space ground)
variable {x : MarkedFamily A a h}
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    {y : Contracted p (baseMap (swiftStrict V t) (diskMap V t))}
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)
variable [IsSeparated b] [IsClosedImmersion k]
    [IsLocallyNoetherian y.target]
variable {u : OriginalFrame x y ψ k b} {s₀ : OriginalNodes x y u} {G : Graphs s₀}
open Cusp (systemClass fast)
open ModifiedCentre (actual_swift_central_line_conormal_degree)
variable {D : Div}
    (F : Factor o l d r g G (actualOriginalSwiftScalarBundle a t D) (oldClass D).2)
    (H : Factor o l d r g G (actual_swift_model_conormal a h) (fun _ => 1))

theorem Factor.scalar_degree (q : IsPullback k b y.base (origin K)) :
    let _ : (space K 1).Over (SpecOf K) := ⟨ground K 1⟩
    eulerDegree K (LineBundleClass.pullback u.D.ν (LineBundleClass.pullback k F.coarse)) =
      pair (systemClass 1 1 0) (oldClass D) := by
  intro p
  rw [F.root,eulerDegree_mk]
  exact (u.component q (actualFastScalarRelativeLine a t D)).trans (scalar_root D)

theorem Factor.det_degree (q : IsPullback k b y.base (origin K)) :
    let _ : (space K 1).Over (SpecOf K) := ⟨ground K 1⟩
    eulerDegree K (LineBundleClass.pullback u.D.ν (LineBundleClass.pullback k H.coarse)) = 0 := by
  intro p
  rw [H.root,eulerDegree_mk]
  exact (u.component q (actual_swift_strict_cartier a h).toInvertibleSheaf).trans
    (actual_swift_central_line_conormal_degree a h o)
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
