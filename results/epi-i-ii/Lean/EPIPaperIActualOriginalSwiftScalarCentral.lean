import EPIPaperIActualOriginalSwiftScalarBundle
import EPIPaperIActualFastScalarRelativeOldProfile
import EPIPaperIActualFastScalarRelativeBridgeProfile
import EPIPaperIRulingFibres
import EPIPaperIOldComponents

/-! The degrees used in the original long and short loop characters
are the restrictions of the actual scalar line on the true strict
fast family. Here the central fibre and every component lift are
the original schematic marked components. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.RelativeCurve
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Hartogs
open EPI.Incidence.Coble.SectionCurve (Oplus total strictClass)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}


open EPI.Incidence.Coble.ModifiedCentre (swiftStrict)
open EPI.Incidence.Coble.Thickness (diskMap baseMap)
open EPI.Incidence.Coble.CurveEuler (curveMap)

open EPI.Incidence.Coble.SpecialUnion (swiftPiece)
open EPI.Incidence.Coble.ModifiedCentre (Old)
open EPI.Incidence.Coble.RulingPoint
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}

abbrev actualSwiftScalarCentralToTotal (V : Cover T s) (t : central e ⟶ Surface W) :
    (swiftStrict V t ⊔ SpecialUnion.special V t).subscheme ⟶ (swiftStrict V t).subscheme :=
  inclusion (show swiftStrict V t ≤ swiftStrict V t ⊔ SpecialUnion.special V t from le_sup_left)

theorem actual_original_swift_scalar_central_component_degrees
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    (o : Old a h) (l : LabelFrame.Atlas V)
    (d : ModifiedFamily.Simultaneous a h) (r : CurveField.Rational V)
    (g : Diagram a h ψ θ) (D : Div) :
    let F := swiftStrict V t ⊔ SpecialUnion.special V t
    let L := (InvertibleSheaf.pullback (actualSwiftScalarCentralToTotal V t)).obj
      (actualOriginalSwiftScalarBundle a t D)
    (∀ j : Ten, j ≠ 0 →
      let _ : (ProjCoordinates.space K 1).Over (Spec (.of K)) := ⟨ProjCoordinates.ground K 1⟩
      ∃ u : ProjCoordinates.space K 1 ⟶ F.subscheme,
        u ≫ F.subschemeι = swiftPiece a h j ∧ IsClosedImmersion u ∧
        ((InvertibleSheaf.pullback u).obj L).eulerDegree K = D.2 j - 2*Kdot D) ∧
    (∀ j : Fin 11,
      let _ : (FiberEquation.center V).subscheme.Over (Spec (.of K)) := ⟨SmoothFiber.centerMap V⟩
      ∃ w : (FiberEquation.center V).subscheme ⟶ F.subscheme,
        w ≫ F.subschemeι = ψ j ∧ IsClosedImmersion w ∧
        ((InvertibleSheaf.pullback w).obj L).eulerDegree K = 0) := by
  intro F L
  let Y := swiftStrict V t
  let k : F.subscheme ⟶ Y.subscheme := actualSwiftScalarCentralToTotal V t
  let H : InvertibleSheaf (AlphaActualSecond V t) := actualFastScalarRelativeLine a t D
  let A : LineBundleClass (AlphaActualSecond V t) := mk H
  let B : InvertibleSheaf Y.subscheme := actualOriginalSwiftScalarBundle a t D
  have hB : mk B = LineBundleClass.pullback Y.subschemeι A :=
    (LineBundleClass.pullback_mk Y.subschemeι H).symm
  have hk : k ≫ Y.subschemeι = F.subschemeι := inclusion_subschemeι _
  have hL : mk L = LineBundleClass.pullback F.subschemeι A := by
    change mk ((InvertibleSheaf.pullback k).obj B) = _
    exact (LineBundleClass.pullback_mk k B).symm.trans
      ((congrArg (LineBundleClass.pullback k) hB).trans
        ((LineBundleClass.pullback_comp k Y.subschemeι A).trans
          (congrArg (fun b : F.subscheme ⟶ AlphaActualSecond V t =>
            LineBundleClass.pullback b A) hk)))
  constructor
  · intro j hj overP
    let : (ProjCoordinates.space K 1).Over (Spec (.of K)) := overP
    have hK : F.subschemeι.ker ≤ (swiftPiece a h j).ker :=
      F.ker_subschemeι.le.trans
        (g.fast_union.le.trans (inf_le_left.trans (iInf_le _ j)))
    let u := IsClosedImmersion.lift F.subschemeι (swiftPiece a h j) hK
    have hu : u ≫ F.subschemeι = swiftPiece a h j :=
      IsClosedImmersion.lift_fac _ _ _
    have : IsClosedImmersion (u ≫ F.subschemeι) :=
      hu.symm ▸ (SpecialUnion.embeddings a h).1 j
    have huC : IsClosedImmersion u := IsClosedImmersion.of_comp_isClosedImmersion u F.subschemeι
    refine ⟨u,hu,huC,?_⟩
    rw [← eulerDegree_mk,← pullback_mk,hL,pullback_comp,hu,pullback_mk,eulerDegree_mk]
    exact actual_fast_scalar_old_exceptional_degree a h D j hj
  · intro j overZ
    let : (FiberEquation.center V).subscheme.Over (Spec (.of K)) := overZ
    have hK : F.subschemeι.ker ≤ (ψ j).ker :=
      F.ker_subschemeι.le.trans
        (g.fast_union.le.trans (inf_le_right.trans (iInf_le _ j)))
    let w := IsClosedImmersion.lift F.subschemeι (ψ j) hK
    have hw : w ≫ F.subschemeι = ψ j := IsClosedImmersion.lift_fac _ _ _
    let : IsLocallyNoetherian (Surface W) := BlowCenter.noetherian W
    let : IsClosedImmersion (centerIn V t) := alpha_actual_second_center_closed (V:=V) h
    let : IsClosedImmersion (ψ j) := g.swift.closed j
    have : IsClosedImmersion (w ≫ F.subschemeι) := hw.symm ▸ (inferInstance : IsClosedImmersion (ψ j))
    have hwC : IsClosedImmersion w := IsClosedImmersion.of_comp_isClosedImmersion w F.subschemeι
    refine ⟨w,hw,hwC,?_⟩
    rw [← eulerDegree_mk,← pullback_mk,hL,pullback_comp,hw,pullback_mk,eulerDegree_mk]
    exact actual_fast_scalar_bridge_degree o l d r g D j

end
end EPI.Incidence.Coble.ActualSecondGeometry
