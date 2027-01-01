import EPIPaperIActualOriginalOldGentleCollar
import EPIPaperIActualOriginalSlowNodeCalibratedRegion
import EPIPaperIActualOldExceptionalCenterTangentLine

/-! The actual old-surface collar factors through the same selected
second-blowup old face. Pull back the actual included gentle equation
before restricting to the exceptional curve; it is the regular radial
generator on the collar, not merely the zero section on E0. The actual
second exceptional coefficient on E0 is the original tangent quadratic. -/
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
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ModifiedChart
open EPI.Incidence.Coble.ActualSecondGeometry EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.SpecialUnion (oldIdeal gentlePiece)
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.PolynomialJet EPI.Leading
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

variable [CharZero K] [IsAlgClosed K]

abbrev actualOldGentleM₀
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :=
  chooseAll h.apart 0
abbrev actualOldGentleCollarA
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :=
  ActualOriginalOldGentleCollar a h 0
abbrev actualOldGentleCollarα
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    RingOf (actualOldGentleM₀ h) 0 →+* actualOldGentleCollarA a h := algebraMap _ _
abbrev actualOldGentleCollarρ
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :=
  (actualOldGentleCollarα a h).comp (actualOriginalOldGentleCollarBaseRead h 0)

/-- Literal whole tangent quadratic in the original old pivot,
before evaluation at either marked node. -/
theorem actual_original_slow_old_tangent_polynomial (V : Cover T s) :
    ExceptionalLine.cut K (SlowContacts.central (V.slow.first 0)) =
      ProjCoordinates.dehom K 0 (MarkLine.actualOriginalOldExceptionalTangentForm V) := by
  have r := (affine_sextic e V.sextic).1.order 0
  rw [SlowContacts.central,(V.slow.first_eq 0).base]
  change ExceptionalLine.cut K (FastContacts.specialBase (T.first 0)) = _
  rw [V.centers.first_base 0,MarkLine.actualOriginalOldExceptionalTangentForm,first_site]
  rw [first_site] at r
  exact MarkLine.cone_formula 0 r.1

/-- Literal selected face ring pullback on the chosen physical old collar. -/
theorem actual_original_old_gentle_collar_face_coordinates
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (ε : actualOldGentleCollarA a h →+* ExceptionalLine.Linear K)
    (hCut : ε.comp ((actualOldGentleCollarα a h).comp (restrictRing (actualOldGentleM₀ h) 0)) = ExceptionalLine.cut K) :
    let E := V.slow.first 0
    ∃ φ : SeamFlat.Surface .old E →+* actualOldGentleCollarA a h,
      φ.comp (onSurface E .old) = actualOldGentleCollarρ a h ∧
      φ (onFace .old E Polynomial.X) = 0 ∧
      φ (verticalRatio E .old) = 0 ∧
      φ (eqn E .old) = actualOldGentleCollarα a h (radius (actualOldGentleM₀ h) 0) ∧
      ε (φ (rad E .old)) = ProjCoordinates.dehom K 0
        (MarkLine.actualOriginalOldExceptionalTangentForm V) := by
  let E := V.slow.first 0
  let ρ := actualOldGentleCollarρ a h
  let η : SeamFlat.Ambient K →+* actualOldGentleCollarA a h := Polynomial.eval₂RingHom ρ 0
  have hBase : baseMap η = ρ := RingHom.ext fun _ => Polynomial.eval₂_C _ _
  have hZero : η Polynomial.X = 0 := Polynomial.eval₂_X _ _
  have hTime : ρ (stepOnPlane K) = 0 := by
    change actualOldGentleCollarα a h (restrictRing (actualOldGentleM₀ h) 0
      (MvPolynomial.map PowerSeries.constantCoeff (MvPolynomial.C PowerSeries.X))) = 0
    rw [MvPolynomial.map_C,PowerSeries.constantCoeff_X,map_zero,map_zero,map_zero]
  have hSpace : η (SeamFlat.space .old E) = 0 := by
    apply (Reconstruct.equation η E .old).mpr
    rw [hBase,hZero,mul_zero]
    exact hTime.symm
  obtain ⟨φ,hφ,_⟩ := hypersurface_lift hSpace
  have hφBase : φ.comp (onSurface E .old) = ρ := (congrArg baseMap hφ).trans hBase
  have hφX : φ (onFace .old E Polynomial.X) = 0 :=
    (DFunLike.congr_fun hφ Polynomial.X).trans hZero
  have hR : φ (verticalRatio E .old) = 0 := hφX
  have hL : E.layer 0 = (MvPolynomial.X 0 : ReesChange.Plane K) := by
    rw [(V.slow.first_eq 0).fixed,MvPolynomial.map_X]
  have hReadL : φ (onSurface E .old (E.layer 0)) = actualOldGentleCollarα a h (radius (actualOldGentleM₀ h) 0) := by
    calc
      _ = ρ (E.layer 0) := RingHom.congr_fun hφBase _
      _ = ρ (MvPolynomial.X 0) := congrArg ρ hL
      _ = _ := by
        change actualOldGentleCollarα a h (restrictRing (actualOldGentleM₀ h) 0
          (MvPolynomial.map PowerSeries.constantCoeff (MvPolynomial.X 0))) = _
        rw [MvPolynomial.map_X]
        rfl
  have hEqn : φ (eqn E .old) = actualOldGentleCollarα a h (radius (actualOldGentleM₀ h) 0) := by
    have hRel := congrArg φ (actual_original_slow_old_face_linear_equation V)
    change φ (eqn E .old) =
      φ (onSurface E .old (E.layer 0) + verticalRatio E .old * onSurface E .old (E.layer 1)) at hRel
    rw [map_add,map_mul,hR,zero_mul,add_zero] at hRel
    exact hRel.trans hReadL
  have hRad : φ (rad E .old) = ρ E.base := RingHom.congr_fun hφBase E.base
  let q : Polys K := MvPolynomial.map PowerSeries.constantCoeff E.base
  have hRaw := congrArg (fun F : Polys K →+* ExceptionalLine.Linear K => F q) hCut
  change ε ((actualOldGentleCollarα a h).comp (restrictRing (actualOldGentleM₀ h) 0) q) =
      ExceptionalLine.cut K q at hRaw
  have hRad0 : ε (ρ E.base) = ExceptionalLine.cut K (SlowContacts.central E) := by
    rw [SlowContacts.central]
    change ε ((actualOldGentleCollarα a h).comp (restrictRing (actualOldGentleM₀ h) 0) q) =
      ExceptionalLine.cut K q
    exact hRaw
  have hQuad := actual_original_slow_old_tangent_polynomial V
  exact ⟨φ,hφBase,hφX,hR,hEqn,(congrArg ε hRad).trans (hRad0.trans hQuad)⟩

end
end EPI.Incidence.Coble.RulingPoint
