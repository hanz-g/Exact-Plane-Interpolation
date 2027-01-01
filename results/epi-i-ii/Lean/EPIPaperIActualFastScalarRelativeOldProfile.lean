import EPIPaperIActualFastScalarRelativeLineClass
import EPIPaperIActualOldCenterSignedPicardClass
import EPIPaperICommonApplicationOldSignedDirection
import EPIPaperICommonLatticeIsometry

/-! Old component restriction of the literal original fast scalar line. The class computation is
isolated from the original family index. Each pullback uses the same old lift, same t, and
native Picard classes. Applications.signed_direction is the exact existing direction-map degree
theorem, with no scaled-cover unification. -/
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

theorem actual_fast_scalar_relative_old_class
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) (D : Div) :
    LineBundleClass.pullback (alphaActualSecondOldLift a h)
      (mk (actualFastScalarRelativeLine a t D)) =
      Lattice.signed (sites_injective e) (D + (2*Kdot D) • canonical) := by
  let p : AlphaActualSecond V t ⟶ Surface W := alphaActualSecondProjection V t
  let j : central e ⟶ AlphaActualSecond V t := alphaActualSecondOldLift a h
  let d := ProjectiveMarks.lifted a.family.changes
  let H : InvertibleSheaf (Surface W) := actualRelativeMarkedWholeLine d D
  let E : InvertibleSheaf (AlphaActualSecond V t) :=
    (alpha_actual_second_exceptional_cartier (V:=V) (t:=t)).toInvertibleSheaf
  let H₀ : LineBundleClass (Surface W) := mk H
  let E₀ : LineBundleClass (AlphaActualSecond V t) := mk E
  let S (B : Div) : LineBundleClass (central e) := Lattice.signed (sites_injective e) B
  have hMK : mk (actualFastScalarRelativeLine a t D) =
      LineBundleClass.pullback p H₀ * E₀ ^ Kdot D :=
    actual_fast_scalar_relative_mk a t D
  have hL : LineBundleClass.pullback t H₀ = S D :=
    (actual_relative_whole_line_pullback_class d PowerSeries.constantCoeff t h D).trans
      (actual_relative_whole_field_class (sites_injective e) h.apart D)
  have hE : LineBundleClass.pullback j E₀ = S (-EPI.Incidence.Coble.J) :=
    actual_second_exceptional_old_signed_picard_class a h
  have hProj : j ≫ p = t := alpha_actual_old_lift_over_first a h
  have hPull : LineBundleClass.pullback j (LineBundleClass.pullback p H₀ * E₀ ^ Kdot D) =
      LineBundleClass.pullback t H₀ * (LineBundleClass.pullback j E₀) ^ Kdot D := by
    rw [LineBundleClass.pullback_mul,LineBundleClass.pullback_comp,hProj,LineBundleClass.pullback_zpow]
  have hJ : -EPI.Incidence.Coble.J = (2:ℤ) • canonical := by
    rw [marked_J,neg_smul,neg_neg]
  have hPow : (S (-EPI.Incidence.Coble.J)) ^ Kdot D =
      S ((2*Kdot D) • canonical) := by
    change (Lattice.signed (sites_injective e) (-EPI.Incidence.Coble.J)) ^ Kdot D =
      Lattice.signed (sites_injective e) ((2*Kdot D) • canonical)
    rw [hJ,← Lattice.signed_scale (sites_injective e) (Kdot D),smul_smul,mul_comm (Kdot D) 2]
  change LineBundleClass.pullback j (mk (actualFastScalarRelativeLine a t D)) =
    S (D+(2*Kdot D) • canonical)
  have h₁ : LineBundleClass.pullback j (mk (actualFastScalarRelativeLine a t D)) =
      LineBundleClass.pullback j (LineBundleClass.pullback p H₀ * E₀ ^ Kdot D) :=
    congrArg (LineBundleClass.pullback j) hMK
  have h₂ : LineBundleClass.pullback t H₀ * (LineBundleClass.pullback j E₀) ^ Kdot D =
      S D * (S (-EPI.Incidence.Coble.J)) ^ Kdot D :=
    congrArg₂ (· * ·) hL (congrArg (fun x : LineBundleClass (central e) => x^Kdot D) hE)
  have h₃ : S D * (S (-EPI.Incidence.Coble.J)) ^ Kdot D =
      S D * S ((2*Kdot D) • canonical) :=
    congrArg (fun x : LineBundleClass (central e) => S D * x) hPow
  have h₄ : S D * S ((2*Kdot D) • canonical) = S (D+(2*Kdot D) • canonical) :=
    (Lattice.signed_add (sites_injective e) D ((2*Kdot D) • canonical)).symm
  exact h₁.trans (hPull.trans (h₂.trans (h₃.trans h₄)))

open EPI.Incidence.Coble.SpecialUnion (swiftPiece parametrization)

theorem actual_fast_scalar_old_exceptional_degree
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (D : Div) (j : Ten) (hj : j ≠ 0) :
    let _ : (ProjCoordinates.space K 1).Over (Spec (.of K)) := ⟨ProjCoordinates.ground K 1⟩
    ((InvertibleSheaf.pullback (swiftPiece a h j)).obj
      (actualFastScalarRelativeLine a t D)).eulerDegree K = D.2 j - 2*Kdot D := by
  intro overP
  let : (ProjCoordinates.space K 1).Over (Spec (.of K)) := overP
  rw [← eulerDegree_mk,← pullback_mk]
  change LineBundleClass.eulerDegree K
    (LineBundleClass.pullback (parametrization h.apart j ≫ alphaActualSecondOldLift a h)
      (mk (actualFastScalarRelativeLine a t D))) = _
  rw [← LineBundleClass.pullback_comp,actual_fast_scalar_relative_old_class a h D]
  change LineBundleClass.eulerDegree K
    (LineBundleClass.pullback (if j = 0 then StrictLine.lifted h.apart
      else MarkLine.directionMap h.apart (chooseAll h.apart) j)
      (Lattice.signed (sites_injective e) (D+(2*Kdot D) • canonical))) = _
  rw [ite_eq_right hj]
  refine (Applications.signed_direction h.apart j (D+(2*Kdot D) • canonical)).trans ?_
  change D.2 j + (2*Kdot D) • (-1 : ℤ) = _
  rw [smul_eq_mul]
  ring

end
end EPI.Incidence.Coble.ActualSecondGeometry
