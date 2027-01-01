import EPIPaperIActualSlowRulingOldTrace
import EPIPaperIActualBridgeExceptionalTraceClass
import EPIPaperIThicknessApply
import EPIPaperISeamGeometry
import EPI.SeamIntegralFiberThree
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-! On the same actual slow ruling, restrict the real second exceptional
line through the regular slow total curve. Its class is the inverse of
the marked two-node trace on Gamma. This is a consequence of the
actual parameter product, not an assumption that the ruled conormal
bundle is split. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
open EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (Old seam swiftStrict gentleStrict)
open EPI.Incidence.Coble.SpecialUnion (oldIdeal gentleBridge)
open EPI.Incidence.Coble.Thickness (diskMap)
open EPI.Incidence.Coble.Hypersurface (principal)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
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

theorem actual_slow_pair_trace_cartier (o : Old a h) (m : OldNodes.Marking o) :
    ((ExceptionalWeight.point (specialList e) 0).comap (FiberEquation.center V).subschemeι).IsEffectiveCartier := by
  let Q := ExceptionalWeight.point (specialList e) 0
  let j := (FiberEquation.center V).subschemeι
  let _ : IsIntegral (FiberEquation.center V).subscheme := IntegralFiber.integral_center a
  have hn : 0 < Nat.card (OldNodes.Swift a h) := by rw [m.count.1]; decide
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp hn).1
  have hx : x.val ∉ (Q.comap j).support := by
    change x.val ∉ ((ExceptionalWeight.point (specialList e) 0).comap
      (FiberEquation.center V).subschemeι).support
    rw [← o.seam_ideals.2]
    intro hx
    have hx' : x.val ∈ ((swiftStrict V t).comap (seam a h)).support ⊓
        ((gentleStrict V t).comap (seam a h)).support := ⟨x.property,hx⟩
    rw [disjoint_iff.mp m.disjoint] at hx'
    exact hx'
  have hg : genericPoint (FiberEquation.center V).subscheme ∉ (Q.comap j).support :=
    ((genericPoint_spec (FiberEquation.center V).subscheme).mem_open_set_iff
      (Q.comap j).support.isClosed.isOpen_compl).mpr ⟨x.val,Set.mem_univ _,hx⟩
  apply (ExceptionalWeight.one_component h.apart 0).isEffectiveCartier.comap_of_isIntegral j
  change genericPoint (FiberEquation.center V).subscheme ∉
    ((Q.support.preimage j.continuous) : Set (FiberEquation.center V).subscheme)
  rw [← support_comap]
  exact hg

theorem actual_slow_ruling_second_exceptional_pair_class (o : Old a h)
    (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (c : Thickness.Family (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t)) :
    LineBundleClass.pullback θ
      (mk (alpha_actual_second_exceptional_cartier (V:=V) (t:=t)).toInvertibleSheaf) =
    (mk (actual_slow_pair_trace_cartier o m).toInvertibleSheaf)⁻¹ := by
  let E := alphaActualSecondExceptionalIdeal V t
  let D := gentleStrict V t
  have hθ : θ.ker = D ⊔ E := g.gentle.2.2.symm
  have hTrace := (actual_slow_ruling_old_trace_eq o g).2
  let hQ := actual_slow_pair_trace_cartier o m
  let hQθ : ((oldIdeal a h).comap θ).IsEffectiveCartier := hTrace.symm ▸ hQ
  have hRes := c.actual_bridge_exceptional_trace_class θ
    (le_sup_left.trans hθ.ge) (alpha_actual_second_exceptional_cartier (V:=V) (t:=t)) hQθ
  exact hRes.trans (congrArg Inv.inv (mk_toInvertibleSheaf_congr hQθ hQ hTrace))

end
end EPI.Incidence.Coble.RulingPoint
