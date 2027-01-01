import EPINativeOriginalSwiftOldExceptionalVertexConormalDegree
import EPINativeOriginalSwiftBridgeConormalDegree
import EPINativeOriginalSwiftVertexIdealGraph
import EPIPaperIEulerGround
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange

/-! Actual internal old/bridge vertex profile on the original fast
modified family. The literal image component is the same projective
line over the fixed ground field, and its actual conormal degree
is one on an old exceptional vertex and zero on a bridge.
No component geometry or numerical degree is assumed. -/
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

open EPI.Incidence.Coble.ModifiedCentre (actual_swift_strict_cartier actual_swift_model_conormal_component_class)
open TauCeti.AlgebraicGeometry (LineBundleClass)

open EPI.Incidence.Coble.SpecialUnion (parametrization)
open EPI.Incidence.Coble.ModifiedCentre (actual_swift_old_exceptional_vertex_conormal_degree)

omit [CharZero K] [IsAlgClosed K] in
private theorem actual_original_vertex_image_profile
    {Y : Scheme.{u}} [Y.Over (SpecOf K)]
    (b : Y ⟶ AlphaActualSecond V t) [IsClosedImmersion b]
    (E : Y ≅ projectiveLine K)
    (hE : E.hom ≫ projectiveLine K ↘ SpecOf K = Y ↘ SpecOf K)
    (hb : b ≫ (diskMap V t ≫ CurveEuler.fieldMap K) = Y ↘ SpecOf K)
    (L : InvertibleSheaf (AlphaActualSecond V t)) (m : ℤ)
    (hdeg : ((InvertibleSheaf.pullback b).obj L).eulerDegree K = m) :
    let J := b.ker
    let _ : J.subscheme.Over (SpecOf K) :=
      ⟨J.subschemeι ≫ (diskMap V t ≫ CurveEuler.fieldMap K)⟩
    (∃ E' : J.subscheme ≅ projectiveLine K,
      E'.hom ≫ projectiveLine K ↘ SpecOf K = J.subscheme ↘ SpecOf K) ∧
      ((InvertibleSheaf.pullback J.subschemeι).obj L).eulerDegree K = m := by
  intro J overJ
  let : J.subscheme.Over (SpecOf K) := overJ
  let f : Y ≅ J.subscheme := asIso b.toImage
  have hf : f.hom ≫ J.subschemeι = b := b.toImage_imageι
  have hfg : f.hom ≫ J.subscheme ↘ SpecOf K = Y ↘ SpecOf K := by
    change f.hom ≫ J.subschemeι ≫ (diskMap V t ≫ CurveEuler.fieldMap K) = _
    rw [← Category.assoc, hf, hb]
  let E' : J.subscheme ≅ projectiveLine K := f.symm ≪≫ E
  have hE' : E'.hom ≫ projectiveLine K ↘ SpecOf K = J.subscheme ↘ SpecOf K := by
    change (f.inv ≫ E.hom) ≫ projectiveLine K ↘ SpecOf K = _
    rw [Category.assoc, hE, ← hfg, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  refine ⟨⟨E', hE'⟩, ?_⟩
  rw [← eulerDegree_mk, ← pullback_mk]
  calc
    _ = eulerDegree K (LineBundleClass.pullback f.hom
        (LineBundleClass.pullback J.subschemeι (mk L))) :=
      (eulerDegree_pullback_of_isIso (k:=K) f.hom hfg _).symm
    _ = eulerDegree K (LineBundleClass.pullback b (mk L)) := by rw [pullback_comp, hf]
    _ = m := by rw [pullback_mk, eulerDegree_mk]; exact hdeg

theorem actual_swift_internal_vertex_conormal_profile
    (o : Old a h) (l : LabelFrame.Atlas V)
    (d : ModifiedFamily.Simultaneous a h) (r : CurveField.Rational V)
    (g : Diagram a h ψ θ) (A : Vertex) (hA : A ≠ lineV) :
    let J := actualSwiftVertexIdeal a h ψ A
    let _ : J.subscheme.Over (SpecOf K) :=
      ⟨J.subschemeι ≫ (diskMap V t ≫ CurveEuler.fieldMap K)⟩
    (∃ E : J.subscheme ≅ projectiveLine K,
      E.hom ≫ projectiveLine K ↘ SpecOf K = J.subscheme ↘ SpecOf K) ∧
    ((InvertibleSheaf.pullback J.subschemeι).obj
      (actual_swift_strict_cartier a h).toInvertibleSheaf).eulerDegree K =
      Sum.elim (fun (_ : Option (Fin 9)) ↦ (1 : ℤ)) (fun (_ : Fin 11) ↦ 0) A := by
  let L : InvertibleSheaf (AlphaActualSecond V t) :=
    (actual_swift_strict_cartier a h).toInvertibleSheaf
  cases A with
  | inl i =>
    cases i with
    | none => exact (hA rfl).elim
    | some i =>
      let j := OldNodes.position (some i)
      let b := swiftPiece a h j
      let : IsClosedImmersion b := (SpecialUnion.embeddings a h).1 j
      let : (ProjCoordinates.space K 1).Over (SpecOf K) := ⟨ProjCoordinates.ground K 1⟩
      have hj : j ≠ 0 := by
        change OldNodes.position (some i) ≠ 0
        rw [OldNodes.at_later]
        exact FastCurve.index_ne i
      have hOldGround : alphaActualSecondOldLift a h ≫ (diskMap V t ≫ CurveEuler.fieldMap K) =
          BlowCenter.family (specialList e) := CurveEuler.old_ground a h
      have hb : b ≫ (diskMap V t ≫ CurveEuler.fieldMap K) = ProjCoordinates.ground K 1 := by
        change (swiftPiece a h j) ≫ (diskMap V t ≫ CurveEuler.fieldMap K) = _
        rw [swiftPiece, Category.assoc, hOldGround, parametrization, ite_eq_right hj]
        rw [SpecialUnion.direction, MarkLine.directionMap, Category.assoc, MarkLine.ground]
      exact actual_original_vertex_image_profile b (CurveEuler.standard K)
        (CurveEuler.standard_ground K) hb L 1
        (actual_swift_old_exceptional_vertex_conormal_degree a h o i)
  | inr j =>
    let Z := (FiberEquation.center V).subscheme
    let : Z.Over (SpecOf K) := ⟨SmoothFiber.centerMap V⟩
    let : IsLocallyNoetherian (Surface W) := BlowCenter.noetherian W
    let : IsClosedImmersion (centerIn V t) := alpha_actual_second_center_closed (V:=V) h
    let : IsClosedImmersion (ψ j) := g.swift.closed j
    have hb : ψ j ≫ (diskMap V t ≫ CurveEuler.fieldMap K) = SmoothFiber.centerMap V := by
      change ψ j ≫ (diskMap V t ≫ CurveEuler.fieldMap K) =
        (FiberEquation.center V).subschemeι ≫ BlowCenter.family (specialList e)
      rw [diskMap, ← Category.assoc, ← Category.assoc, g.swift.above j, centerIn,
        Category.assoc _ t (BlowCenter.family W), h.square.w,
        Category.assoc, Category.assoc, CurveEuler.closed_base, Category.comp_id]
    have hdeg : ((InvertibleSheaf.pullback (ψ j)).obj L).eulerDegree K = 0 :=
      actual_swift_bridge_conormal_degree o l d r g j
    obtain ⟨e, he⟩ := r
    let E : Z ≅ projectiveLine K := e ≪≫ CurveEuler.standard K
    have hE : E.hom ≫ projectiveLine K ↘ SpecOf K = Z ↘ SpecOf K := by
      change (e.hom ≫ (CurveEuler.standard K).hom) ≫ projectiveLine K ↘ SpecOf K = _
      rw [Category.assoc, CurveEuler.standard_ground]
      exact he
    exact actual_original_vertex_image_profile (ψ j) E hE hb L 0 hdeg

end
end EPI.Incidence.Coble.RulingPoint
