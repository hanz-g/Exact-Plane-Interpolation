import EPIPaperIActualOriginalSlowNodeCalibratedRegion
import EPIPaperIActualSlowTwoGonNormalizedEdge

/-! The first actual localized slow-chart stage. Retain its exact original
Roof, Charts, localized point, Cartesian section square and three ideal
readbacks, so the final open lift uses these SAME witnesses. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.ActualSecondGeometry EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.ModifiedChart EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.ModifiedCentre (seam gentleStrict)
open EPI.Incidence.Coble.SpecialUnion (oldIdeal)
open EPI.Incidence.Coble.CenterMeet (residue Classified)
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ BlowCenter.Surface W}
variable {P₀ : Fin 2 → Geometric K} {y : Input → PowerSeries K}
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}

private abbrev S₀ (V : Cover T s) := V.slow.first 0
private abbrev A₀ (V : Cover T s) := SeamFlat.Surface .old (S₀ V)
private abbrev Q₀ (V : Cover T s) := SeamAffine.Curve (S₀ V) .old
private abbrev k₀ (V : Cover T s) := onSurface (S₀ V) .old ((S₀ V).layer 1)
private abbrev l₀ (V : Cover T s) := onSurface (S₀ V) .old ((S₀ V).layer 0)
private abbrev r₀ (V : Cover T s) := verticalRatio (S₀ V) .old

/-- The actual closed slow chart localized at its literal pole coefficient. -/
abbrev ActualOriginalSlowOldKLocalized (V : Cover T s) :=
  Localization.Away (cut (S₀ V) .old (k₀ V))

abbrev actualOriginalSlowOldKChartMap (V : Cover T s) :
    A₀ V →+* ActualOriginalSlowOldKLocalized V :=
  (algebraMap (Q₀ V) (ActualOriginalSlowOldKLocalized V)).comp (cut (S₀ V) .old)

omit [CharZero K] [IsAlgClosed K] in
private theorem calibrated_localized_cut_lift
    (aE : Entire (S₀ V)) (φ : A₀ V →+* K)
    (hφ : φ (eqn (S₀ V) .old) = 0) (hk : φ (k₀ V) ≠ 0) :
    ∃ ε : ActualOriginalSlowOldKLocalized V →+* K,
      ε.comp (actualOriginalSlowOldKChartMap V) = φ := by
  let B := Q₀ V
  let A := ActualOriginalSlowOldKLocalized V
  let c := cut (S₀ V) .old
  let α : B →+* A := algebraMap _ _
  have hker : c.ker ≤ φ.ker := by
    intro z hz
    have hz' : c z = 0 := RingHom.mem_ker.mp hz
    obtain ⟨w,hw⟩ := (cut_zero aE.base .old z).mp hz'
    apply RingHom.mem_ker.mpr
    change φ z = 0
    rw [hw,map_mul,show φ (eqn (S₀ V) .old) = 0 from hφ,zero_mul]
  let φ₀ := c.liftOfSurjective (cut_surj (S₀ V) .old) ⟨φ,hker⟩
  have hφ₀ : φ₀.comp c = φ := c.liftOfSurjective_comp (cut_surj (S₀ V) .old) ⟨φ,hker⟩
  have hUnit : IsUnit (φ₀ (c (k₀ V))) := by
    have he := RingHom.congr_fun hφ₀ (k₀ V)
    exact he.symm ▸ isUnit_iff_ne_zero.mpr hk
  let ε : A →+* K := IsLocalization.Away.lift (c (k₀ V)) hUnit
  have hε : ε.comp α = φ₀ := IsLocalization.Away.lift_comp (S := A) (g := φ₀) _ hUnit
  refine ⟨ε,?_⟩
  change ε.comp (α.comp c) = φ
  rw [← RingHom.comp_assoc,hε,hφ₀]

omit [CharZero K] [IsAlgClosed K] in
theorem actual_original_localized_slow_equation (aE : Entire (S₀ V)) :
    let σ := actualOriginalSlowOldKChartMap V
    σ (r₀ V) * σ (k₀ V) = -σ (l₀ V) := by
  let σ := actualOriginalSlowOldKChartMap V
  have he : cut (S₀ V) .old (eqn (S₀ V) .old) = 0 :=
    (cut_zero aE.base .old _).mpr (dvd_refl _)
  have hzero : σ (eqn (S₀ V) .old) = 0 := by
    change (algebraMap (Q₀ V) (ActualOriginalSlowOldKLocalized V))
      (cut (S₀ V) .old (eqn (S₀ V) .old)) = 0
    rw [he,map_zero]
  have hl := congrArg σ (actual_original_slow_old_face_linear_equation V)
  change σ (eqn (S₀ V) .old) = σ (l₀ V + r₀ V * k₀ V) at hl
  rw [hzero,map_add,map_mul] at hl
  linear_combination -hl

/-- This record retains the actual localized region over the original
selected slow chart, including its exact native ideal readbacks. -/
structure ActualOriginalSlowThetaKChart
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)
    (b : Bool) where
  roof : Roof (alphaActualSecondCenter V t) (baseCentre (S₀ V))
    (entry (ProjectiveMarks.lifted a.family.changes)
      (chooseAll (ProjectiveMarks.lifted a.family.changes) 0) 0)
    (within (chooseAll (ProjectiveMarks.lifted a.family.changes) 0) 0)
  charts : Charts (S₀ V)
  evalK : ActualOriginalSlowOldKLocalized V →+* K
  node : SpecOf K ⟶ pullback (toCurve roof (charts .old))
    (ofRing (algebraMap (Q₀ V) (ActualOriginalSlowOldKLocalized V)))
  sectionArrow : sectionRegion roof (charts .old) ⟶
    ((alphaActualSecondCenter V t).comap
      (EPI.Incidence.Coble.RelativeCurve.slowIdeal V W).subschemeι).blowup
  sectionSquare : IsPullback (pullback.fst (toFace roof (charts .old)) (slice (S₀ V) .old))
    sectionArrow (toModification roof (charts .old))
    ((alphaActualSecondCenter V t).blowupMap
      (EPI.Incidence.Coble.RelativeCurve.slowIdeal V W).subschemeι)
  nodeMod : node ≫ pullback.fst (toCurve roof (charts .old))
      (ofRing (algebraMap (Q₀ V) (ActualOriginalSlowOldKLocalized V))) ≫
      pullback.fst (toFace roof (charts .old)) (slice (S₀ V) .old) ≫
      toModification roof (charts .old) = OldNodes.slow V h.apart b ≫ θ
  nodeEval : node ≫ pullback.snd (toCurve roof (charts .old))
      (ofRing (algebraMap (Q₀ V) (ActualOriginalSlowOldKLocalized V))) = ofRing evalK
  calibrated : match b with
    | false => 2 * (point e 0)^5 *
      ((SlowContacts.endVector (point e) b) 0 * evalK (actualOriginalSlowOldKChartMap V (k₀ V))) =
        -(pairs (point e)^2)
    | true => (SlowContacts.endVector (point e) b) 0 *
      evalK (actualOriginalSlowOldKChartMap V (k₀ V)) = -1
  oldIdealRead : (oldIdeal a h).comap (toModification roof (charts .old)) =
    (principal (r₀ V)).comap (toFace roof (charts .old))
  exceptionalIdealRead : (alphaActualSecondExceptionalIdeal V t).comap
      (toModification roof (charts .old)) =
    (principal (rad (S₀ V) .old)).comap (toFace roof (charts .old))
  strictIdealRead : (gentleStrict V t).comap (toModification roof (charts .old)) =
    (principal (eqn (S₀ V) .old)).comap (toFace roof (charts .old))

set_option maxHeartbeats 670000 in
theorem actual_original_slow_theta_K_chart_data
    (g : Diagram a h ψ θ) (l : Classified V P₀ y W)
    (hs : s ∈ sections v Cusp.slow) (b : Bool) :
    Nonempty (ActualOriginalSlowThetaKChart a h θ b) := by
  let d := ProjectiveMarks.lifted a.family.changes
  let L := chooseAll d 0
  let E := S₀ V
  let J := alphaActualSecondCenter V t
  let P := OldNodes.slow V h.apart b
  let D := gentleStrict V t
  let A := ActualOriginalSlowOldKLocalized V
  let α : Q₀ V →+* A := algebraMap _ _
  let σ := actualOriginalSlowOldKChartMap V
  obtain ⟨r,C,φ,x,hxMod,hxFace,_,_,hKn,hCal,hO,hE,hD⟩ :=
    actual_original_slow_node_calibrated_old_region a h l hs b
  let F := C .old
  let m := ModifiedCentre.initial a h d L 0
  let _ : IsLocallyNoetherian (BlowCenter.Surface W) := BlowCenter.noetherian W
  let _ : IsOpenImmersion (entry d L 0) := m.left
  let _ : IsOpenImmersion (within L 0) := m.right
  have hLabel := (actual_slow_two_gon_edge_same_original_labels g b).1
  have hNode : x ≫ toModification r F = P ≫ θ := hxMod.trans hLabel.symm
  have hθK : θ.ker = D ⊔ alphaActualSecondExceptionalIdeal V t := g.gentle.2.2.symm
  have hθ : D ≤ θ.ker := le_sup_left.trans hθK.ge
  have hφIdeal : (principal (eqn E .old)).comap (ofRing φ) = ⊥ := by
    calc
      _ = ((principal (eqn E .old)).comap (toFace r F)).comap x := by
        rw [← comap_comp,hxFace]
      _ = (D.comap (toModification r F)).comap x :=
        congrArg (fun I' => I'.comap x) hD.symm
      _ = D.comap (P ≫ θ) := by rw [← comap_comp,hNode]
      _ = ⊥ := (Scheme.IdealSheafData.le_ker_iff_comap_eq_bot D (P ≫ θ)).mp
         (hθ.trans (Scheme.Hom.le_ker_comp P θ))
  have hφEq : φ (eqn E .old) = 0 := by
    rw [ofRing,Hypersurface.pull] at hφIdeal
    exact (principal_bot _).mp hφIdeal
  obtain ⟨ε,hε⟩ := calibrated_localized_cut_lift (V:=V) m.both.slow φ hφEq hKn
  let φ₀ : Q₀ V →+* K := ε.comp α
  have hφ₀ : φ₀.comp (cut E .old) = φ :=
    (RingHom.comp_assoc (cut E .old) α ε).trans hε
  let S := sectionRegion r F
  have hSlice := (RulingPoint.compose (A := A₀ V) (B := Q₀ V) (L := K)
    (cut E .old) φ₀).trans (congrArg (PlaneBase.ofRing (R := A₀ V) (S := K)) hφ₀)
  have hxD : x ≫ toFace r F = PlaneBase.ofRing (R:=Q₀ V) (S:=K) φ₀ ≫ slice E .old :=
    hxFace.trans hSlice.symm
  let xD : SpecOf K ⟶ S := pullback.lift x (PlaneBase.ofRing (R:=Q₀ V) (S:=K) φ₀) hxD
  have hxD₁ : xD ≫ pullback.fst (toFace r F) (slice E .old) = x := pullback.lift_fst ..
  have hxD₂ : xD ≫ toCurve r F = PlaneBase.ofRing (R:=Q₀ V) (S:=K) φ₀ := pullback.lift_snd ..
  let Z := pullback (toCurve r F) (PlaneBase.ofRing (R:=Q₀ V) (S:=A) α)
  have hxLoc : xD ≫ toCurve r F = PlaneBase.ofRing (R:=A) (S:=K) ε ≫ PlaneBase.ofRing (R:=Q₀ V) (S:=A) α :=
    hxD₂.trans (RulingPoint.compose α ε).symm
  let xLoc : SpecOf K ⟶ Z := pullback.lift xD (PlaneBase.ofRing (R:=A) (S:=K) ε) hxLoc
  let k₁ := pullback.fst (toCurve r F) (PlaneBase.ofRing (R:=Q₀ V) (S:=A) α)
  let k₂ := pullback.snd (toCurve r F) (PlaneBase.ofRing (R:=Q₀ V) (S:=A) α)
  have hxLoc₁ : xLoc ≫ k₁ = xD := pullback.lift_fst ..
  have hxLoc₂ : xLoc ≫ k₂ = PlaneBase.ofRing (R:=A) (S:=K) ε := pullback.lift_snd ..
  obtain ⟨jD,hSq⟩ := section_square r F m.both.slow m.other m.slow
  have hLocMod : xLoc ≫ k₁ ≫ pullback.fst (toFace r F) (slice E .old) ≫
      toModification r F = P ≫ θ := by
    calc
      _ = (xLoc ≫ k₁) ≫ pullback.fst (toFace r F) (slice E .old) ≫
          toModification r F := (Category.assoc _ _ _).symm
      _ = xD ≫ pullback.fst (toFace r F) (slice E .old) ≫
          toModification r F :=
        congrArg (fun f => f ≫ pullback.fst (toFace r F) (slice E .old) ≫
          toModification r F) hxLoc₁
      _ = (xD ≫ pullback.fst (toFace r F) (slice E .old)) ≫
          toModification r F := (Category.assoc _ _ _).symm
      _ = x ≫ toModification r F := congrArg (fun f => f ≫ toModification r F) hxD₁
      _ = P ≫ θ := hNode
  have hεK : ε (σ (k₀ V)) = φ (k₀ V) := RingHom.congr_fun hε (k₀ V)
  refine ⟨{
    roof := r, charts := C, evalK := ε, node := xLoc,
    sectionArrow := jD, sectionSquare := hSq, nodeMod := hLocMod,
    nodeEval := hxLoc₂, calibrated := ?_, oldIdealRead := hO,
    exceptionalIdealRead := hE, strictIdealRead := hD}⟩
  unfold σ at hεK
  cases b <;> rw [hεK] <;> exact hCal

end
end EPI.Incidence.Coble.RulingPoint
