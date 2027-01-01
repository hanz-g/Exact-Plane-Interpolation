import EPIPaperIActualOriginalGentleOldConormalDegree
import EPIPaperIActualSlowRulingSecondExceptionalPairClass
import EPINativeActualOldCenterSignedRestrictionDegree

/-! The SAME actual original slow conormal line has degree zero on the
native bridge Γ and the already verified degree one on old E0. The
actual class over Γ is the restriction of -J+2D₀, using the physical
parameter product rather than an abstract multidegree assumption. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (Old gentleStrict)
open EPI.Incidence.Coble.SpecialUnion (gentlePiece oldIdeal)
open EPI.Incidence.Coble.RulingPoint EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Thickness (diskMap)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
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

def actualOriginalGentleBridgeComponent (g : Diagram a h ψ θ) :
    (FiberEquation.center V).subscheme ⟶ (gentleStrict V t).subscheme :=
  IsClosedImmersion.lift (gentleStrict V t).subschemeι θ
    ((gentleStrict V t).ker_subschemeι.le.trans
      (le_sup_left.trans g.gentle.2.2.le))

theorem actual_original_gentle_bridge_component_fac (g : Diagram a h ψ θ) :
    actualOriginalGentleBridgeComponent g ≫ (gentleStrict V t).subschemeι = θ :=
  IsClosedImmersion.lift_fac _ _ _

/-- Exact class on the native original Γ: the two first marked exceptional
factors survive the physical second exceptional cancellation. -/
theorem actual_original_gentle_bridge_conormal_class
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (c : Thickness.Family (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t)) :
    LineBundleClass.pullback θ (mk (actual_gentle_strict_cartier a h).toInvertibleSheaf) =
      LineBundleClass.pullback (FiberEquation.center V).subschemeι
        (Lattice.signed (sites_injective e)
          ((-EPI.Incidence.Coble.J + actualOldExceptionalIdealClass 0) +
            actualOldExceptionalIdealClass 0)) := by
  let C := FiberEquation.center V
  let j := C.subschemeι
  let E₀ := ExceptionalWeight.point (specialList e) 0
  let hC := alpha_actual_center_effectiveCartier a h
  let hE₀ := (ExceptionalWeight.one_component h.apart 0).isEffectiveCartier
  let B := slowIdeal V W
  let hB := a.family.surface.2.isEffectiveCartier
  let hE := alpha_actual_second_exceptional_cartier (V:=V) (t:=t)
  let Bc := mk hB.toInvertibleSheaf
  let Ec := mk hE.toInvertibleSheaf
  let D₀ := actualOldExceptionalIdealClass 0
  let Ac : LineBundleClass (central e) := Lattice.signed (sites_injective e) (-EPI.Incidence.Coble.J)
  let Qc : LineBundleClass (central e) := Lattice.signed (sites_injective e) D₀
  have hAc : mk hC.toInvertibleSheaf = Ac := actual_original_old_center_signed_picard_class a h
  have hQc : mk hE₀.toInvertibleSheaf = Qc :=
    actual_original_old_exceptional_signed_class h.apart 0
  have hBC : B.comap t = C * E₀ := FiberEquation.special_slow h a.family.toGlobal
  let hBC' : (B.comap t).IsEffectiveCartier :=
    hBC.symm ▸ TauCeti.isEffectiveCartier_mul hC hE₀
  have hBase : LineBundleClass.pullback t Bc = Ac * Qc := by
    calc
      _ = mk hBC'.toInvertibleSheaf := hB.pullback_mk_toInvertibleSheaf hBC'
      _ = mk (TauCeti.isEffectiveCartier_mul hC hE₀).toInvertibleSheaf :=
        mk_toInvertibleSheaf_congr hBC' (TauCeti.isEffectiveCartier_mul hC hE₀) hBC
      _ = mk hC.toInvertibleSheaf * mk hE₀.toInvertibleSheaf := mk_toInvertibleSheaf_mul hC hE₀
      _ = Ac * Qc := congrArg₂ (· * ·) hAc hQc
  let hQ := actual_slow_pair_trace_cartier o m
  have hQclass : LineBundleClass.pullback j (mk hE₀.toInvertibleSheaf) = mk hQ.toInvertibleSheaf :=
    hE₀.pullback_mk_toInvertibleSheaf hQ
  have hExc : LineBundleClass.pullback θ Ec = (LineBundleClass.pullback j Qc)⁻¹ := by
    calc
      _ = (mk hQ.toInvertibleSheaf)⁻¹ := actual_slow_ruling_second_exceptional_pair_class o m g c
      _ = (LineBundleClass.pullback j (mk hE₀.toInvertibleSheaf))⁻¹ :=
        congrArg Inv.inv hQclass.symm
      _ = _ := congrArg (fun x : LineBundleClass (central e) =>
        (LineBundleClass.pullback j x)⁻¹) hQc
  let p := alphaActualSecondProjection V t
  have hθp : θ ≫ p = j ≫ t := g.gentle.2.1
  have hSigned : (Ac * Qc) * Qc =
      (Lattice.signed (sites_injective e) ((-EPI.Incidence.Coble.J + D₀) + D₀) :
        LineBundleClass (central e)) := by
    have h₁ : Ac * Qc = (Lattice.signed (sites_injective e)
        (-EPI.Incidence.Coble.J + D₀) : LineBundleClass (central e)) :=
      (Lattice.signed_add (sites_injective e) (-EPI.Incidence.Coble.J) D₀).symm
    exact (congrArg (fun x : LineBundleClass (central e) => x * Qc) h₁).trans
      (Lattice.signed_add (sites_injective e) (-EPI.Incidence.Coble.J + D₀) D₀).symm
  calc
    _ = LineBundleClass.pullback θ (LineBundleClass.pullback p Bc * Ec⁻¹) :=
      congrArg (LineBundleClass.pullback θ) (actual_gentle_strict_ideal_class a h)
    _ = LineBundleClass.pullback (θ ≫ p) Bc * (LineBundleClass.pullback θ Ec)⁻¹ := by
      rw [LineBundleClass.pullback_mul,LineBundleClass.pullback_inv,LineBundleClass.pullback_comp]
    _ = LineBundleClass.pullback (j ≫ t) Bc * ((LineBundleClass.pullback j Qc)⁻¹)⁻¹ :=
      congrArg₂ (· * ·) (congrArg (fun f => LineBundleClass.pullback f Bc) hθp)
        (congrArg Inv.inv hExc)
    _ = LineBundleClass.pullback j (Ac * Qc) * LineBundleClass.pullback j Qc := by
      rw [← LineBundleClass.pullback_comp,hBase,inv_inv]
    _ = LineBundleClass.pullback j ((Ac * Qc) * Qc) :=
      (LineBundleClass.pullback_mul j (Ac * Qc) Qc).symm
    _ = _ := congrArg (LineBundleClass.pullback j) hSigned

theorem actual_original_gentle_bridge_conormal_degree
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (c : Thickness.Family (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t)) :
    let _ : (FiberEquation.center V).subscheme.Over (Spec (.of K)) := ⟨SmoothFiber.centerMap V⟩
    ((InvertibleSheaf.pullback (actualOriginalGentleBridgeComponent g)).obj
      (actualOriginalGentleConormalBundle a h)).eulerDegree K = 0 := by
  intro overC
  let : (FiberEquation.center V).subscheme.Over (Spec (.of K)) := overC
  let q := (gentleStrict V t).subschemeι
  let j := actualOriginalGentleBridgeComponent g
  let B := (actual_gentle_strict_cartier a h).toInvertibleSheaf
  let M := actualOriginalGentleConormalBundle a h
  let D₀ := actualOldExceptionalIdealClass 0
  let D := (-EPI.Incidence.Coble.J + D₀) + D₀
  have hClass : mk ((InvertibleSheaf.pullback j).obj M) =
      LineBundleClass.pullback (FiberEquation.center V).subschemeι
        (Lattice.signed (sites_injective e) D) := by
    calc
      _ = LineBundleClass.pullback j (mk M) := (LineBundleClass.pullback_mk j M).symm
      _ = LineBundleClass.pullback j (LineBundleClass.pullback q (mk B)) :=
        congrArg (LineBundleClass.pullback j) (LineBundleClass.pullback_mk q B).symm
      _ = LineBundleClass.pullback (j ≫ q) (mk B) := LineBundleClass.pullback_comp j q _
      _ = LineBundleClass.pullback θ (mk B) :=
        congrArg (fun k => LineBundleClass.pullback k (mk B)) (actual_original_gentle_bridge_component_fac g)
      _ = _ := actual_original_gentle_bridge_conormal_class o m g c
  have hPair : pair D EPI.Incidence.Coble.J = 0 := by
    have hJ : pair EPI.Incidence.Coble.J EPI.Incidence.Coble.J = -4 := by
      rw [EPI.Incidence.Coble.marked_J,EPI.Incidence.Coble.pair_scale,
        EPI.Incidence.Coble.scale_pair,EPI.Incidence.Coble.canonical_square]
      norm_num
    have hD₀ : pair D₀ EPI.Incidence.Coble.J = -2 := by
      change 0 * 6 - ∑ i : Ten, (if i = 0 then (1 : ℤ) else 0)*2 = -2
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
      · norm_num
      · intro i _ hi
        simp [hi]
    change pair ((-EPI.Incidence.Coble.J + D₀) + D₀) EPI.Incidence.Coble.J = 0
    rw [pair_add,pair_add,pair_neg,hJ,hD₀]
    norm_num
  have hd := congrArg (LineBundleClass.eulerDegree K) hClass
  rw [LineBundleClass.eulerDegree_mk] at hd
  exact hd.trans ((actual_original_old_center_signed_degree a h D).trans hPair)

end
end EPI.Incidence.Coble.ActualSecondGeometry
