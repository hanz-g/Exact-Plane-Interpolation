import EPIPaperIActualOriginalPairZeroOldEndpointIdentity
import EPIPaperIRulingFibres

/-! The actual edge in the original slow two-gon has exactly the
same normalized branch label on the bridge and the native tangent
label on the old exceptional component. This is equality of arrows
in the marked second blowup, not equality of points under projection. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
open EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (seam)
open EPI.Incidence.Coble.SpecialUnion (gentlePiece)
open EPI.Incidence.Coble.FirstNormalNativeLine EPI.Incidence.Coble.FirstNormalNativeConductor
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)}
variable {θ : (FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t}

theorem actual_slow_two_gon_edge_same_original_labels
    (g : Diagram a h ψ θ) (b : Bool) :
    OldNodes.slow V h.apart b ≫ θ = OldNodes.slow V h.apart b ≫ seam a h ∧
    OldNodes.tangentPoint (SlowContacts.separated (opens e)) b ≫ gentlePiece a h =
      OldNodes.slow V h.apart b ≫ seam a h := by
  let P := OldNodes.slow V h.apart b
  let z := P ≫ seam a h
  let J := (gentlePiece a h).ker ⊔ θ.ker
  obtain ⟨E,hE⟩ := g.slow_edges
  let y := OldNodes.inj K b ≫ E.hom
  have hy : y ≫ J.subschemeι = z := hE b
  have hJ : J ≤ z.ker := by
    calc
      J = J.subschemeι.ker := J.ker_subschemeι.symm
      _ ≤ (y ≫ J.subschemeι).ker := Scheme.Hom.le_ker_comp y J.subschemeι
      _ = z.ker := congrArg Scheme.Hom.ker hy
  let _ : IsClosedImmersion θ := g.gentle.1
  let l := IsClosedImmersion.lift θ z (le_sup_right.trans hJ)
  have hl : l ≫ θ = z := IsClosedImmersion.lift_fac _ _ _
  let c := centerIn V t
  let p := alphaActualSecondProjection V t
  let _ : IsClosedImmersion c := alpha_actual_second_center_closed (V := V) h
  have htl : θ ≫ p = c := g.gentle.2.1
  have hsl : seam a h ≫ p = c := seam_above a h
  have hlP : l = P := by
    apply (cancel_mono c).mp
    calc
      l ≫ c = (l ≫ θ) ≫ p := by rw [Category.assoc,htl]
      _ = z ≫ p := congrArg (fun q => q ≫ p) hl
      _ = P ≫ c := by change (P ≫ seam a h) ≫ p = _; rw [Category.assoc,hsl]
  refine ⟨(congrArg (fun q => q ≫ θ) hlP.symm).trans hl,?_⟩
  let Q := OldNodes.tangentPoint (SlowContacts.separated (opens e)) b
  have hP : P ≫ (FiberEquation.center V).subschemeι =
      Q ≫ OldNodes.exceptional h.apart 0 :=
    (OldNodes.first_sections V h.apart).choose_spec.1 b
  have hPiece : gentlePiece a h = OldNodes.exceptional h.apart 0 ≫ alphaActualSecondOldLift a h := rfl
  have hSeam : seam a h = (FiberEquation.center V).subschemeι ≫ alphaActualSecondOldLift a h := rfl
  calc
    Q ≫ gentlePiece a h = (Q ≫ OldNodes.exceptional h.apart 0) ≫ alphaActualSecondOldLift a h := by
      rw [hPiece]
      exact (Category.assoc Q (OldNodes.exceptional h.apart 0) (alphaActualSecondOldLift a h)).symm
    _ = (P ≫ (FiberEquation.center V).subschemeι) ≫ alphaActualSecondOldLift a h :=
      congrArg (fun q => q ≫ alphaActualSecondOldLift a h) hP.symm
    _ = P ≫ seam a h := by rw [hSeam,Category.assoc]

theorem actual_slow_two_gon_edge_same_normalized_branch
    (g : Diagram a h ψ θ)
    (E : (FiberEquation.center V).subscheme ≅ space K 1)
    (hν : (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e) =
      actualOriginalMarkedSexticToPlane K e) (b : Bool) :
    actualOriginalPairZeroBinaryEndpoint K e b ≫ E.inv ≫ θ =
      OldNodes.tangentPoint (SlowContacts.separated (opens e)) b ≫ gentlePiece a h := by
  have hE := actual_original_pair_zero_binary_endpoint_same_old_mark K e E hν h.apart b
  have hG := actual_slow_two_gon_edge_same_original_labels g b
  calc
    _ = (actualOriginalPairZeroBinaryEndpoint K e b ≫ E.inv) ≫ θ := (Category.assoc _ _ _).symm
    _ = OldNodes.slow V h.apart b ≫ θ := congrArg (fun u => u ≫ θ) hE
    _ = OldNodes.slow V h.apart b ≫ seam a h := hG.1
    _ = _ := hG.2.symm

end
end EPI.Incidence.Coble.RulingPoint
