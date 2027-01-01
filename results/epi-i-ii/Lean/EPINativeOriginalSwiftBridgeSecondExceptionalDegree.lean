import EPINativeOriginalSwiftBridgeOldTrace
import EPIPaperIActualBridgeExceptionalTraceClass
import EPIPaperIThicknessSimultaneous

/-! The actual second exceptional ideal on the original marked fast
bridge has degree two. Use the genuine simultaneous smoothing Family,
the exact same bridge's two-point Cartier trace and the native common
parameter-product class comparison. No numerical degree assumption. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.ExceptionalWeight
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.RadialChart hiding principal
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Smoothing

open EPI.Incidence.Coble.SeamAffine
variable {Y : Scheme.{u}} {F : Expansion K 11} {E : Expansion K 1}
variable {p : Y ⟶ BlowCenter.Surface W} {q : Y ⟶ SpecOf (Polys (PowerSeries K))}


open EPI.Incidence.Coble.ModifiedCentre (Presentation swiftStrict gentleStrict)
open EPI.Incidence.Coble.SpecialUnion (oldIdeal swiftBridge gentleBridge)
open EPI.Incidence.Coble.SplitSections (excluded omitted)
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
variable [CharZero K] [IsAlgClosed K]

open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.Incidence.Coble.CenterMeet (residue)
variable {j : Ten} {z : Fin 2 → K} {i : Fin 2}

open EPI.Incidence.Coble.OldNodes (factor star plane fast slow)
open EPI.Incidence.Coble.ModifiedCentre (seam Old)
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.FiberEquation (center)
variable {x : SpecOf K ⟶ (FiberEquation.center V).subscheme}

open EPI.Incidence.Coble.SpecialNode (fastLabel)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}

open EPI.Incidence.Coble.SpecialUnion (swiftJoin gentleJoin swiftPiece gentlePiece)
open TauCeti.AlgebraicGeometry (InvertibleSheaf projectiveLine)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_toInvertibleSheaf_congr mk_toInvertibleSheaf_mul eulerDegree_mk eulerDegree_mul_of_smooth)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

open EPI.Incidence.Coble.Thickness (diskMap)
open TauCeti.AlgebraicGeometry.LineBundleClass
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}

theorem actual_swift_bridge_second_exceptional_degree
    (o : Old a h) (l : LabelFrame.Atlas V)
    (d : ModifiedFamily.Simultaneous a h) (r : CurveField.Rational V)
    (g : Diagram a h ψ θ) (j : Fin 11) :
    let _ : (FiberEquation.center V).subscheme.Over (SpecOf K) := ⟨SmoothFiber.centerMap V⟩
    ((InvertibleSheaf.pullback (ψ j)).obj
      (alpha_actual_second_exceptional_cartier (V:=V) (t:=t)).toInvertibleSheaf).eulerDegree K = 2 := by
  intro overZ
  let Z := (FiberEquation.center V).subscheme
  let : Z.Over (SpecOf K) := overZ
  let hQ := (actual_swift_bridge_old_trace o g.swift l j).2
  let hE := alpha_actual_second_exceptional_cartier (V:=V) (t:=t)
  let Q : TauCeti.AlgebraicGeometry.LineBundleClass Z := mk hQ.toInvertibleSheaf
  let B : TauCeti.AlgebraicGeometry.LineBundleClass Z :=
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback (ψ j) (mk hE.toInvertibleSheaf)
  have hTraceD : hQ.toInvertibleSheaf.eulerDegree K = (-2 : ℤ) :=
    actual_swift_bridge_old_trace_degree o g.swift l j r
  have c := (Thickness.simultaneous o d r g).1.family
  have hClass : B = Q⁻¹ :=
    c.actual_bridge_exceptional_trace_class (ψ j) (g.swift.inside j) hE hQ
  obtain ⟨e,he⟩ := r
  let E : Z ≅ projectiveLine K := e ≪≫ CurveEuler.standard K
  have hEover : E.hom ≫ projectiveLine K ↘ SpecOf K = SmoothFiber.centerMap V := by
    change (e.hom ≫ (CurveEuler.standard K).hom) ≫ projectiveLine K ↘ SpecOf K = _
    rw [Category.assoc, CurveEuler.standard_ground]
    exact he
  let : E.hom.IsOver (SpecOf K) := (Scheme.Hom.isOver_iff _).mpr hEover
  let : IsProper (Z ↘ SpecOf K) := SmoothFiber.center_proper V
  let : SmoothOfRelativeDimension 1 (Z ↘ SpecOf K) := SmoothFiber.center_smooth a
  let : GeometricallyConnected (Z ↘ SpecOf K) := E.geometricallyConnected_of_projectiveLine
  let : ConnectedSpace Z := GeometricallyConnected.connectedSpace_of_subsingleton (Z ↘ SpecOf K)
  have hDegQ : eulerDegree K Q = (-2 : ℤ) :=
    (eulerDegree_mk K hQ.toInvertibleSheaf).trans hTraceD
  have hSum : eulerDegree K Q + eulerDegree K B = 0 := by
    calc
      _ = eulerDegree K (Q*B) := (eulerDegree_mul_of_smooth K Q B).symm
      _ = 0 := by rw [hClass, mul_inv_cancel, eulerDegree_one]
  rw [← eulerDegree_mk, ← pullback_mk]
  change eulerDegree K B = 2
  omega

end
end EPI.Incidence.Coble.RulingPoint
