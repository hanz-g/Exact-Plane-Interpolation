import EPIPaperICommonFastModelPathFrames
import EPIPaperICommonFastModelResidualClasses

/-! I, §7.2. Joint triviality on the original exceptional forest. -/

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
/-! I, §7.2. Triviality on the full exceptional forest of the original contraction. -/
open ProjCoordinates (space ground)
variable {B : LineBundleClass (swiftStrict V t).subscheme}

include o l d r g in
theorem InnerUnit.forest_unit (w : InnerUnit a h ψ B) :
    OnPart (swiftStrict V t).subschemeι B (forest a h ψ) := by
  let v := (swiftStrict V t).subschemeι
  have p : v.ker ≤ forest a h ψ := by
    rw [show v = (swiftStrict V t).subschemeι from rfl,ker_subschemeι]
    exact le_sup_left.trans ((whole g).le.trans inf_le_right)
  have r₀ (i : Vertex) (z : i ≠ lineV) : OnPart v B (actualSwiftVertexIdeal a h ψ i) := by
    have c : v.ker ≤ actualSwiftVertexIdeal a h ψ i := by
      rw [show v = (swiftStrict V t).subschemeι from rfl,ker_subschemeι]
      exact le_sup_left.trans ((whole g).le.trans
        ((path_cover (actualSwiftVertexIdeal a h ψ) _).mp le_rfl i))
    exact w i z _ (same_closed_scheme v _ c)
  apply join_parts v (K:=K) p _ _ (Or.inl (separated_paths o l g))
  · apply frame_path v B (fun i => actualSwiftVertexIdeal a h ψ
      (longVertices (actualSwiftLongInternalOrder i))) 14
      (long_tree o l d r g) (p.trans inf_le_left)
    intro i _
    exact r₀ _ (vertices_simple.1.ne (show actualSwiftLongInternalOrder i ≠ 0 from
      Fin.ne_of_val_ne (by change min (i+1) 15 ≠ 0;omega)))
  apply frame_path v B (fun i => actualSwiftVertexIdeal a h ψ
    (shortVertices (actualSwiftShortInternalOrder i))) 4
    (short_tree o l d r g) (p.trans inf_le_right)
  intro i _
  exact r₀ _ (vertices_simple.2.1.ne (show actualSwiftShortInternalOrder i ≠ 0 from
    Fin.ne_of_val_ne (by change min (i+1) 5 ≠ 0;omega)))
end

section
/-! I, §7.2. The two actual corrected classes are trivial on the entire forest. -/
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
variable {u : OriginalFrame x y ψ k b} {s₀ : OriginalNodes x y u} (G : Graphs s₀)

/-- Both classes become trivial on the same schematic forest.
This includes all gluing conditions inside the two trees. -/
theorem Graphs.both_on_forest (D : Div) :
    let t₀ := (swiftStrict V t).subschemeι
    let H := forest a h ψ
    OnPart t₀ (G.remainder o l d r g (actualOriginalSwiftScalarBundle a t D)
        (oldClass D).2) H ∧
    OnPart t₀ (G.remainder o l d r g (actual_swift_model_conormal a h)
        (fun _ => 1)) H := by
  obtain ⟨a,b⟩ := G.neutralize o l d r g D
  exact ⟨a.forest_unit o l d r g,b.forest_unit o l d r g⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
