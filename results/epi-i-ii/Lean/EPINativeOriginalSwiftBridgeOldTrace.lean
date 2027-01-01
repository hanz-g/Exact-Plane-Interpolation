import EPIPaperIRulingFibres
import EPIPaperIEulerRational
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic

/-! Each actual fast exceptional ruling meets the old surface in its
own two distinct reduced rational labels. Pulling that genuine pair to
the very same centre P¹ yields the exact Cartier ideal and degree -2.
No choice of points or new numerical input is made. -/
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

private theorem actual_fast_label_cartier (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) (α : Marked.Label) :
    (OldNodes.fast V h.apart α).ker.IsEffectiveCartier := by
  let : SmoothOfRelativeDimension 1 (SmoothFiber.centerMap V) := SmoothFiber.center_smooth a
  let : IsSeparated (SmoothFiber.centerMap V) := by
    unfold SmoothFiber.centerMap
    infer_instance
  exact (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (f:=SmoothFiber.centerMap V) (s:=OldNodes.fast V h.apart α)
    (hs:=(OldNodes.fast_cut V h.apart).ground α)).isEffectiveCartier

theorem actual_swift_bridge_old_trace
    (o : Old a h) (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V) (j : Fin 11) :
    (oldIdeal a h).comap (ψ j) =
      (OldNodes.fast V h.apart (j.castAdd 11)).ker *
        (OldNodes.fast V h.apart (j.natAdd 11)).ker ∧
    ((oldIdeal a h).comap (ψ j)).IsEffectiveCartier := by
  let A := oldIdeal a h
  let b := ψ j
  let r₀ := OldNodes.fast V h.apart (j.castAdd 11)
  let r₁ := OldNodes.fast V h.apart (j.natAdd 11)
  let : IsLocallyNoetherian (Surface W) := BlowCenter.noetherian W
  let : IsClosedImmersion (centerIn V t) := alpha_actual_second_center_closed (V:=V) h
  let : IsClosedImmersion b := s.closed j
  let : IsClosedImmersion r₀ := (OldNodes.labelled o).1.closed _
  let : IsClosedImmersion r₁ := (OldNodes.labelled o).1.closed _
  have h0 : swiftPoint a h (j.castAdd 11) = r₀ ≫ b :=
    (s.paired l _ j).mpr (.inl rfl)
  have h1 : swiftPoint a h (j.natAdd 11) = r₁ ≫ b :=
    (s.paired l _ j).mpr (.inr rfl)
  have hp : A ⊔ b.ker = (r₀ ≫ b).ker ⊓ (r₁ ≫ b).ker := by
    rw [← h0, ← h1]
    exact SwiftSections.pair_ideal o s l j
  have hne : (j.castAdd 11 : Marked.Label) ≠ j.natAdd 11 := by
    intro hh
    have hv : j.val = 11 + j.val := congrArg Fin.val hh
    omega
  let P := (r₀ ≫ b).ker
  let Q := (r₁ ≫ b).ker
  have hPQ : P ⊔ Q = ⊤ := by
    change (r₀ ≫ b).ker ⊔ (r₁ ≫ b).ker = ⊤
    rw [ModifiedCentre.misses_iff, comap_comp, ProjectiveMarks.pull_kernel]
    exact (ModifiedCentre.misses_iff _ _).mp ((OldNodes.labelled o).1.separate hne)
  have hMul : P ⊓ Q = P * Q := by
    apply Scheme.IdealSheafData.ext
    funext U
    have h : P.ideal U ⊔ Q.ideal U = ⊤ := by
      have he := congrArg (fun D : (AlphaActualSecond V t).IdealSheafData ↦ D.ideal U) hPQ
      simpa only [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply,
        Scheme.IdealSheafData.ideal_top, Pi.top_apply] using he
    change P.ideal U ⊓ Q.ideal U = P.ideal U * Q.ideal U
    exact (Ideal.mul_eq_inf_of_isCoprime ((Ideal.isCoprime_iff_sup_eq).mpr h)).symm
  have hAB : A.comap b = r₀.ker * r₁.ker := by
    calc
      A.comap b = (A ⊔ b.ker).comap b := by rw [comap_sup, b.comap_ker_self, sup_bot_eq]
      _ = (P ⊓ Q).comap b := congrArg (fun D ↦ D.comap b) hp
      _ = (P * Q).comap b := congrArg (fun D ↦ D.comap b) hMul
      _ = r₀.ker * r₁.ker := by
        change ((r₀ ≫ b).ker * (r₁ ≫ b).ker).comap b = _
        rw [comap_mul, Scheme.Hom.comap_ker_comp_of_isClosedImmersion,
          Scheme.Hom.comap_ker_comp_of_isClosedImmersion]
  exact ⟨hAB, hAB.symm ▸ TauCeti.isEffectiveCartier_mul
    (actual_fast_label_cartier a h _) (actual_fast_label_cartier a h _)⟩

theorem actual_swift_bridge_old_trace_degree
    (o : Old a h) (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V) (j : Fin 11) (r : CurveField.Rational V) :
    let _ : (FiberEquation.center V).subscheme.Over (SpecOf K) := ⟨SmoothFiber.centerMap V⟩
    ((actual_swift_bridge_old_trace o s l j).2.toInvertibleSheaf).eulerDegree K = (-2 : ℤ) := by
  intro overZ
  let Z := (FiberEquation.center V).subscheme
  let : Z.Over (SpecOf K) := overZ
  obtain ⟨e,he⟩ := r
  let E : Z ≅ projectiveLine K := e ≪≫ CurveEuler.standard K
  have hE : E.hom ≫ projectiveLine K ↘ SpecOf K = SmoothFiber.centerMap V := by
    change (e.hom ≫ (CurveEuler.standard K).hom) ≫ projectiveLine K ↘ SpecOf K = _
    rw [Category.assoc, CurveEuler.standard_ground]
    exact he
  let : E.hom.IsOver (SpecOf K) := (Scheme.Hom.isOver_iff _).mpr hE
  let : IsProper (Z ↘ SpecOf K) := by
    change IsProper (SmoothFiber.centerMap V)
    rw [← hE]
    infer_instance
  let : SmoothOfRelativeDimension 1 (Z ↘ SpecOf K) := SmoothFiber.center_smooth a
  let : GeometricallyConnected (Z ↘ SpecOf K) := E.geometricallyConnected_of_projectiveLine
  let : ConnectedSpace Z := GeometricallyConnected.connectedSpace_of_subsingleton (Z ↘ SpecOf K)
  have hV : CurveEuler.Value K (CurveEuler.O Z) 1 1 :=
    (CurveEuler.reference K).move E.inv (by
      change E.inv ≫ SmoothFiber.centerMap V = _
      rw [← hE, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
  let : Module.Finite K (Cohomology (InvertibleSheaf.trivial Z).obj 0) := hV.finite 0
  let : Module.Finite K (Cohomology (InvertibleSheaf.trivial Z).obj 1) := hV.finite 1
  let r₀ := OldNodes.fast V h.apart (j.castAdd 11)
  let r₁ := OldNodes.fast V h.apart (j.natAdd 11)
  let h0 := actual_fast_label_cartier a h (j.castAdd 11)
  let h1 := actual_fast_label_cartier a h (j.natAdd 11)
  let : IsClosedImmersion r₀ := (OldNodes.labelled o).1.closed _
  let : IsClosedImmersion r₁ := (OldNodes.labelled o).1.closed _
  let : IsIso (r₀.ker.subschemeι ≫ Z ↘ SpecOf K) :=
    Scheme.Hom.isIso_ker_subschemeι_comp r₀ ((OldNodes.fast_cut V h.apart).ground _)
  let : IsIso (r₁.ker.subschemeι ≫ Z ↘ SpecOf K) :=
    Scheme.Hom.isIso_ker_subschemeι_comp r₁ ((OldNodes.fast_cut V h.apart).ground _)
  have hdeg0 : h0.toInvertibleSheaf.eulerDegree K = (-1 : ℤ) :=
    h0.eulerDegree_toInvertibleSheaf_eq_neg_one_of_isIso K r₀.ker
  have hdeg1 : h1.toInvertibleSheaf.eulerDegree K = (-1 : ℤ) :=
    h1.eulerDegree_toInvertibleSheaf_eq_neg_one_of_isIso K r₁.ker
  have htrace := actual_swift_bridge_old_trace o s l j
  have hclass : mk htrace.2.toInvertibleSheaf = mk h0.toInvertibleSheaf * mk h1.toInvertibleSheaf :=
    (mk_toInvertibleSheaf_congr htrace.2 (TauCeti.isEffectiveCartier_mul h0 h1) htrace.1).trans
      (mk_toInvertibleSheaf_mul h0 h1)
  change htrace.2.toInvertibleSheaf.eulerDegree K = _
  rw [← eulerDegree_mk, hclass, eulerDegree_mul_of_smooth, eulerDegree_mk, eulerDegree_mk, hdeg0, hdeg1]
  norm_num

end
end EPI.Incidence.Coble.RulingPoint
