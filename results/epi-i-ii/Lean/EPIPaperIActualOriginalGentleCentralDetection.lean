import EPIPaperIActualOriginalGentleBridgeConormalDegree
import EPIPaperICentralUnion
import EPIActualClosedUnionNativeDetection
import EPIThickeningCentralDivisor
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! Factor the actual old and bridge components through the literal central gentle union, and use their actual scheme ideals to detect sections of the same conormal. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict Old)
open EPI.Incidence.Coble.RulingPoint (Diagram)
open EPI.Incidence.Coble.SpecialUnion (oldIdeal special gentlePiece gentleBridge)
open EPI.Incidence.Coble.Thickness (diskMap)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]

variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}

variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}

abbrev actualGentleCentralToTotal (V : Cover T s) (t : central e ⟶ Surface W) :
    (gentleStrict V t ⊔ SpecialUnion.special V t).subscheme ⟶ (gentleStrict V t).subscheme :=
  inclusion (show gentleStrict V t ≤ gentleStrict V t ⊔ SpecialUnion.special V t from le_sup_left)

def actualGentleCentralOld (o : Old a h) :
    ProjCoordinates.space K 1 ⟶ (gentleStrict V t ⊔ SpecialUnion.special V t).subscheme :=
  IsClosedImmersion.lift (gentleStrict V t ⊔ SpecialUnion.special V t).subschemeι (gentlePiece a h)
    ((gentleStrict V t ⊔ SpecialUnion.special V t).ker_subschemeι.le.trans
      ((SpecialUnion.fibres o).2.le.trans inf_le_left))

def actualGentleCentralBridge (o : Old a h) (g : Diagram a h ψ θ) :
    (FiberEquation.center V).subscheme ⟶ (gentleStrict V t ⊔ SpecialUnion.special V t).subscheme :=
  IsClosedImmersion.lift (gentleStrict V t ⊔ SpecialUnion.special V t).subschemeι θ
    ((gentleStrict V t ⊔ SpecialUnion.special V t).ker_subschemeι.le.trans
      ((SpecialUnion.fibres o).2.le.trans (inf_le_right.trans g.gentle.2.2.le)))

theorem actual_original_gentle_central_factors (o : Old a h) (g : Diagram a h ψ θ) :
    let j := actualGentleCentralToTotal V t
    let u := actualGentleCentralOld o
    let w := actualGentleCentralBridge o g
    u ≫ j = actualOriginalGentleOldComponent o ∧
      w ≫ j = actualOriginalGentleBridgeComponent g ∧
      IsClosedImmersion u ∧ IsClosedImmersion w ∧ u.ker ⊓ w.ker = ⊥ := by
  intro j u w
  let F := gentleStrict V t ⊔ SpecialUnion.special V t
  have hu : u ≫ F.subschemeι = gentlePiece a h := IsClosedImmersion.lift_fac _ _ _
  have hw : w ≫ F.subschemeι = θ := IsClosedImmersion.lift_fac _ _ _
  have hj : j ≫ (gentleStrict V t).subschemeι = F.subschemeι := inclusion_subschemeι _
  have ho : u ≫ j = actualOriginalGentleOldComponent o := by
    apply (cancel_mono (gentleStrict V t).subschemeι).1
    rw [Category.assoc,hj,hu,actual_original_gentle_old_component_fac]
  have hb : w ≫ j = actualOriginalGentleBridgeComponent g := by
    apply (cancel_mono (gentleStrict V t).subschemeι).1
    rw [Category.assoc,hj,hw,actual_original_gentle_bridge_component_fac]
  have : IsClosedImmersion (u ≫ F.subschemeι) := by
    rw [hu]
    exact (SpecialUnion.embeddings a h).2
  have huC : IsClosedImmersion u := IsClosedImmersion.of_comp_isClosedImmersion u F.subschemeι
  have : IsClosedImmersion (w ≫ F.subschemeι) := by rw [hw]; exact g.gentle.1
  have hwC : IsClosedImmersion w := IsClosedImmersion.of_comp_isClosedImmersion w F.subschemeι
  have hmap : (u.ker ⊓ w.ker).map F.subschemeι = (⊥ : F.subscheme.IdealSheafData).map F.subschemeι := by
    simp only [Scheme.IdealSheafData.map_inf,Scheme.IdealSheafData.map_ker,hu,hw,
      Scheme.IdealSheafData.map_bot,ker_subschemeι]
    exact g.slow_union.symm
  have hcov : u.ker ⊓ w.ker = ⊥ := by
    simpa only [comap_map_of_isClosedImmersion_comp] using
      congrArg (fun B => B.comap F.subschemeι) hmap
  exact ⟨ho,hb,huC,hwC,hcov⟩

theorem actual_original_gentle_central_section_detection (o : Old a h) (g : Diagram a h ψ θ)
    (s₀ : Γ(((InvertibleSheaf.pullback (actualGentleCentralToTotal V t)).obj
      (actualOriginalGentleConormalBundle a h)).obj,⊤)) :
    let L := (InvertibleSheaf.pullback (actualGentleCentralToTotal V t)).obj
      (actualOriginalGentleConormalBundle a h)
    (actualGentleCentralOld o).pullbackSections L.obj ⊤ s₀ = 0 →
    (actualGentleCentralBridge o g).pullbackSections L.obj ⊤ s₀ = 0 → s₀ = 0 := by
  intro L hu hw
  obtain ⟨_,_,huC,hwC,hcov⟩ := actual_original_gentle_central_factors o g
  have := huC
  have := hwC
  let b : EPI.ActualNormalConnecting.unitLine
      (gentleStrict V t ⊔ SpecialUnion.special V t).subscheme ⟶ L.obj := L.obj.unitHomEquivTop.symm s₀
  have hzero {Y : Scheme.{u}} (k : Y ⟶ (gentleStrict V t ⊔ SpecialUnion.special V t).subscheme)
      (hk : k.pullbackSections L.obj ⊤ s₀ = 0) :
      (Scheme.Modules.pullback k).map b = 0 := by
    let N := (Scheme.Modules.pullback k).obj L.obj
    have H := unitHomEquivTop_symm_pullbackSections k L.obj s₀
    rw [hk] at H
    let zeroN : EPI.ActualNormalConnecting.unitLine Y ⟶ N := 0
    have h0 : N.unitHomEquivTop.symm 0 = zeroN :=
      N.unitHomEquivTop.injective ((N.unitHomEquivTop.apply_symm_apply 0).trans
        (unitHomEquivTop_zero N).symm)
    change N.unitHomEquivTop.symm 0 = (Scheme.Modules.pullbackObjUnitIso k).inv ≫
      (Scheme.Modules.pullback k).map b at H
    exact (cancel_epi (Scheme.Modules.pullbackObjUnitIso k).inv).1
      (H.symm.trans (h0.trans (comp_zero (f := (Scheme.Modules.pullbackObjUnitIso k).inv)).symm))
  have hb : b = 0 := EPI.ActualClosedBoundary.native_hom_eq_zero_of_pullbacks_on_closed_union
    (actualGentleCentralOld o) (actualGentleCentralBridge o g) hcov
    (EPI.ExtRow.Thickening.frames_line L) b (hzero _ hu) (hzero _ hw)
  exact (L.obj.unitHomEquivTop.apply_symm_apply s₀).symm.trans
    ((congrArg (fun f : EPI.ActualNormalConnecting.unitLine
      (gentleStrict V t ⊔ SpecialUnion.special V t).subscheme ⟶ L.obj => L.obj.unitHomEquivTop f) hb).trans (unitHomEquivTop_zero L.obj))

end
end EPI.Incidence.Coble.ActualSecondGeometry
