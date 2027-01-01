import EPIPaperICommonFastModelRationalTree

/-! I, §7.1. Both internal paths are rational trees with H¹(O) = 0, with their original scheme structures. -/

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
/-! I, §7.1. At each attachment along the long chain use the original seam, including its ideal. -/
include o l d r g in
theorem internal_line (B : Vertex) (u : B ≠ lineV) :
    RationalLine K (actualSwiftVertexIdeal a h ψ B) :=
  (actual_swift_internal_vertex_conormal_profile o l d r g B u).1

abbrev longPath (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)) :=
  actualSwiftLongPrefix a h ψ actualSwiftLongInternalOrder 14

abbrev shortPath (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)) :=
  actualSwiftShortPrefix a h ψ actualSwiftShortInternalOrder 4

include o l d r g in
theorem long_tree : Tree K (longPath a h ψ) := by
  apply of_path (fun i => actualSwiftVertexIdeal a h ψ
    (longVertices (actualSwiftLongInternalOrder i))) 14
  · intro i _
    refine internal_line o l d r g _ (vertices_simple.1.ne (show _ ≠ 0 from ?_))
    apply Fin.ne_of_val_ne
    change min (i+1) 15 ≠ 0
    omega
  intro i t
  obtain ⟨q,_,hq,j⟩ := actual_swift_long_ordered_prefix_endpoint o g.swift l
    actualSwiftLongInternalOrder i i le_rfl
    (by intro n _;change 0 < min (n+1) 15;omega)
    (by left;change min (i+1) 15 + 1 = min (i+1+1) 15;omega)
    (by intro n _ _;left;change min (n+1) 15 + 1 < min (i+1+1) 15;omega)
  exact ⟨q,hq,j⟩
end

section
/-! I, §7.1. The two exceptional fibres have vanishing H¹ for functions. -/
include o l d r g in
theorem short_tree : Tree K (shortPath a h ψ) := by
  apply of_path (fun i => actualSwiftVertexIdeal a h ψ
    (shortVertices (actualSwiftShortInternalOrder i))) 4
  · intro i _
    refine internal_line o l d r g _ (vertices_simple.2.1.ne (show _ ≠ 0 from ?_))
    apply Fin.ne_of_val_ne
    change min (i+1) 5 ≠ 0
    omega
  intro i t
  obtain ⟨q,_,hq,j⟩ := actual_swift_short_ordered_prefix_endpoint o g.swift l
    actualSwiftShortInternalOrder i i le_rfl
    (by intro n _;change 0 < min (n+1) 5;omega)
    (by left;change min (i+1) 5 + 1 = min (i+1+1) 5;omega)
    (by intro n _ _;left;change min (n+1) 5 + 1 < min (i+1+1) 5;omega)
  exact ⟨q,hq,j⟩

include o l d r g in
theorem exceptional_h_one :
    Subsingleton (Cohomology (InvertibleSheaf.trivial (longPath a h ψ).subscheme).obj 1) ∧
    Subsingleton (Cohomology (InvertibleSheaf.trivial (shortPath a h ψ).subscheme).obj 1) :=
  ⟨(long_tree o l d r g).h_one,(short_tree o l d r g).h_one⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
