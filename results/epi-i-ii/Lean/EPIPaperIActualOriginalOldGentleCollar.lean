import EPIPaperIRulingDirections
import EPIPaperIActualTangentCone

/-! A true affine open collar of the original old first-exceptional
slope chart, containing its entire radius-zero line. Localize the old
radial ring at the ACTUAL moving separator, and compare through the
same original first blowup. This allows included Cartier generators to
be compared BEFORE their zero restriction to the old exceptional. -/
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
open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.PlaneBase (ofRing)
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ BlowCenter.Surface W}
attribute [local instance 2100] Field.toCommRing


theorem actual_original_radius_zero_constantCoeff :
    (ExceptionalLine.cut K).comp
      (MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))) =
    (MvPolynomial.map (σ := Fin 1) PowerSeries.constantCoeff).comp
      (ExceptionalLine.cut (PowerSeries K)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,MvPolynomial.map_C,ExceptionalLine.cut_C]
  · intro k
    fin_cases k <;> simp [ExceptionalLine.cut]

variable [CharZero K]

abbrev actualOriginalOldGentleCollarBaseRead
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (i : Fin 2) : Polys (PowerSeries K) →+* RingOf (chooseAll h.apart 0) i :=
  (restrictRing (chooseAll h.apart 0) i).comp (MvPolynomial.map PowerSeries.constantCoeff)

abbrev actualOriginalOldGentleCollarDen
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (i : Fin 2) : RingOf (chooseAll h.apart 0) i :=
  actualOriginalOldGentleCollarBaseRead h i
    (filterPoly (chooseAll (ProjectiveMarks.lifted a.family.changes) 0) i)

abbrev ActualOriginalOldGentleCollar
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (i : Fin 2) := Localization.Away (actualOriginalOldGentleCollarDen a h i)

theorem actual_original_old_gentle_collar
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (i : Fin 2) :
    let d := ProjectiveMarks.lifted a.family.changes
    let L := chooseAll d 0
    let M := chooseAll h.apart 0
    let A := ActualOriginalOldGentleCollar a h i
    let α : RingOf M i →+* A := algebraMap _ _
    ∃ (lam : RingOf L i →+* A) (ε : A →+* ExceptionalLine.Linear K),
      lam.comp (restrictRing L i) = α.comp (actualOriginalOldGentleCollarBaseRead h i) ∧
      ofRing α ≫ RadialChart.entry h.apart M i ≫ t =
        ofRing lam ≫ RadialChart.entry d L i ∧
      ofRing ε ≫ ofRing α = ExceptionalLine.inside M i ∧
      ε.comp ((α.comp (restrictRing M i))) = ExceptionalLine.cut K := by
  let d := ProjectiveMarks.lifted a.family.changes
  let L := chooseAll d 0
  let M := chooseAll h.apart 0
  let δ := actualOriginalOldGentleCollarDen a h i
  let A := ActualOriginalOldGentleCollar a h i
  let α : RingOf M i →+* A := algebraMap _ _
  let ρ₀ := actualOriginalOldGentleCollarBaseRead h i
  let ρ := α.comp ρ₀
  have hUnit : IsUnit (ρ (filterPoly L i)) :=
    IsLocalization.Away.algebraMap_isUnit (S:=A) δ
  let lam : RingOf L i →+* A := IsLocalization.Away.lift (filterPoly L i) hUnit
  have hLam : lam.comp (restrictRing L i) = ρ :=
    IsLocalization.Away.lift_comp (S:=RingOf L i) (g:=ρ) (filterPoly L i) hUnit
  obtain ⟨φ,hφ⟩ := RulingPoint.reverse (ExceptionalLine.inside M i)
  have hCut : φ.comp (restrictRing M i) = ExceptionalLine.cut K := by
    apply RulingPoint.faithful
    calc
      _ = ofRing φ ≫ within M i := (RulingPoint.compose (restrictRing M i) φ).symm
      _ = ExceptionalLine.inside M i ≫ within M i :=
        congrArg (fun k => k ≫ within M i) hφ
      _ = ofRing (ExceptionalLine.cut K) := ExceptionalLine.inside_within M i
  have hMask : φ δ = 1 := by
    calc
      _ = ExceptionalLine.cut K
          (MvPolynomial.map PowerSeries.constantCoeff (filterPoly L i)) :=
        RingHom.congr_fun hCut _
      _ = MvPolynomial.map PowerSeries.constantCoeff
          (ExceptionalLine.cut (PowerSeries K) (filterPoly L i)) :=
        RingHom.congr_fun (actual_original_radius_zero_constantCoeff (K:=K)) _
      _ = 1 := by rw [ExceptionalLine.mask_one,map_one]
  have hDen : IsUnit (φ δ) := hMask.symm ▸ isUnit_one
  let ε : A →+* ExceptionalLine.Linear K := IsLocalization.Away.lift δ hDen
  have hε : ε.comp α = φ := IsLocalization.Away.lift_comp (S:=A) (g:=φ) δ hDen
  let g := ofRing α
  let u := ofRing lam
  let _ : IsOpenImmersion g := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom α))
    dsimp only [α,A,ActualOriginalOldGentleCollar]
    infer_instance
  have hMatch : g ≫ within M i ≫ PlaneBase.affine PowerSeries.constantCoeff 2 =
      u ≫ within L i := by
    change ofRing α ≫ ofRing (restrictRing M i) ≫
      ofRing (MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R:=K))) =
        ofRing lam ≫ ofRing (restrictRing L i)
    rw [← Category.assoc,RulingPoint.compose,RulingPoint.compose,RulingPoint.compose,hLam]
  have hEntry := entry_agree h d L M i g u hMatch
  have hεArrow : ofRing ε ≫ ofRing α = ExceptionalLine.inside M i :=
    (RulingPoint.compose α ε).trans ((congrArg (fun f => ofRing f) hε).trans hφ)
  have hεCut : ε.comp (α.comp (restrictRing M i)) = ExceptionalLine.cut K :=
    (RingHom.comp_assoc (restrictRing M i) α ε).symm.trans
      ((congrArg (fun f => f.comp (restrictRing M i)) hε).trans hCut)
  exact ⟨lam,ε,hLam,hEntry,hεArrow,hεCut⟩

end
end EPI.Incidence.Coble.RulingPoint
