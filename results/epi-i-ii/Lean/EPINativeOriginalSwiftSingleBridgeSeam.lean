import EPIPaperIRulingFibres
import EPIPaperITwoOldLines

/-! Each original individual old component meets a bridge in exactly its own labelled reduced rational point, or has empty scheme intersection. The two-point ideal is the actual one on the same original simultaneous smoothing. -/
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

open EPI.Incidence.Coble.OldNodes (factor star plane fast slow position)
open EPI.Incidence.Coble.ModifiedCentre (seam Old)
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.FiberEquation (center)
variable {x : SpecOf K ⟶ (FiberEquation.center V).subscheme}

open EPI.Incidence.Coble.SpecialNode (fastLabel)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}

open EPI.Incidence.Coble.SpecialUnion (swiftJoin gentleJoin swiftPiece gentlePiece)
variable (o : Old a h)


open EPI.Incidence.Coble.TwoBranches (support_range)

-- Ideals form a modular rather than a distributive lattice.
-- Use the actual comaximal pair of reduced marked points on every affine.
private theorem native_sup_inf_eq_sup_left_of_coprime {X : Scheme.{u}}
    (A P Q : X.IdealSheafData) (hPQ : P ⊔ Q = ⊤) (hAQ : A ⊔ Q = ⊤) :
    A ⊔ (P ⊓ Q) = A ⊔ P := by
  apply Scheme.IdealSheafData.ext
  funext U
  have hpq : P.ideal U ⊔ Q.ideal U = ⊤ := by
    have hh := congrArg (fun D : X.IdealSheafData ↦ D.ideal U) hPQ
    simpa only [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply,
      Scheme.IdealSheafData.ideal_top, Pi.top_apply] using hh
  have haq : A.ideal U ⊔ Q.ideal U = ⊤ := by
    have hh := congrArg (fun D : X.IdealSheafData ↦ D.ideal U) hAQ
    simpa only [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply,
      Scheme.IdealSheafData.ideal_top, Pi.top_apply] using hh
  change A.ideal U ⊔ (P.ideal U ⊓ Q.ideal U) = A.ideal U ⊔ P.ideal U
  rw [← Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hpq), Ideal.sup_mul_eq_of_coprime_right haq]

private theorem swiftPoint_closed_at_label (o : Old a h) (α : Marked.Label) :
    IsClosedImmersion (swiftPoint a h α) := by
  let : IsClosedImmersion (OldNodes.fast V h.apart α) := (OldNodes.labelled o).1.closed α
  let : IsClosedImmersion (seam a h) := SpecialUnion.seam_closed a h
  exact inferInstanceAs (IsClosedImmersion (OldNodes.fast V h.apart α ≫ seam a h))

private theorem old_vertex_le_label_ideal
    (i : Option (Fin 9)) (α : Marked.Label) (hα : oldEnd α = i) :
    (swiftPiece a h (position i)).ker ≤ (swiftPoint a h α).ker := by
  let : IsClosedImmersion (swiftPiece a h (position i)) := (SpecialUnion.embeddings a h).1 _
  refine (le_radical _).trans ?_
  rw [← vanishingIdeal_support]
  apply vanishingIdeal_le_ker_of_range_subset
  intro p hp
  obtain ⟨q, rfl⟩ := hp
  have hq : q = star K := Subsingleton.elim _ _
  rw [hq, support_range]
  exact (original_end a h α i).mpr hα

private theorem old_vertex_misses_label_ideal (o : Old a h)
    (i : Option (Fin 9)) (α : Marked.Label) (hα : oldEnd α ≠ i) :
    (swiftPiece a h (position i)).ker ⊔ (swiftPoint a h α).ker = ⊤ := by
  let : IsClosedImmersion (swiftPiece a h (position i)) := (SpecialUnion.embeddings a h).1 _
  let : IsClosedImmersion (swiftPoint a h α) := swiftPoint_closed_at_label o α
  apply (support_eq_bot_iff _).mp
  rw [support_sup]
  refine le_antisymm ?_ bot_le
  intro x hx
  have hB : x ∈ (swiftPiece a h (position i)).ker.support := hx.1
  have hP : x ∈ (swiftPoint a h α).ker.support := hx.2
  change x ∈ ((swiftPiece a h (position i)).ker.support : Set _) at hB
  change x ∈ ((swiftPoint a h α).ker.support : Set _) at hP
  rw [support_range] at hB hP
  obtain ⟨q, rfl⟩ := hP
  have hq : q = star K := Subsingleton.elim _ _
  rw [hq] at hB
  exact (hα ((original_end a h α i).mp hB)).elim

private theorem actual_bridge_old_ends_distinct (j : Fin 11) :
    oldEnd (j.castAdd 11) ≠ oldEnd (j.natAdd 11) := by
  revert j
  decide +kernel

theorem actual_swift_single_old_bridge_intersection
    (o : Old a h) (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V)
    (i : Option (Fin 9)) (j : Fin 11) :
    (swiftPiece a h (position i)).ker ⊔ (ψ j).ker =
      if oldEnd (j.castAdd 11) = i then (swiftPoint a h (j.castAdd 11)).ker
      else if oldEnd (j.natAdd 11) = i then (swiftPoint a h (j.natAdd 11)).ker
      else ⊤ := by
  let A := (swiftPiece a h (position i)).ker
  let B := (ψ j).ker
  let P := (swiftPoint a h (j.castAdd 11)).ker
  let Q := (swiftPoint a h (j.natAdd 11)).ker
  have hOld : oldIdeal a h ≤ A := Scheme.Hom.le_ker_comp _ _
  have hPair : oldIdeal a h ⊔ B = P ⊓ Q := SwiftSections.pair_ideal o s l j
  have hMeet : A ⊔ B = A ⊔ (P ⊓ Q) := by
    rw [← hPair, ← sup_assoc, sup_eq_left.mpr hOld]
  have hLabels : (j.castAdd 11 : Marked.Label) ≠ j.natAdd 11 := by
    intro hh
    have hv : j.val = 11 + j.val := congrArg Fin.val hh
    omega
  let c := (OldNodes.labelled o).1
  let : IsClosedImmersion (seam a h) := SpecialUnion.seam_closed a h
  let : IsClosedImmersion (OldNodes.fast V h.apart (j.castAdd 11)) := c.closed _
  let : IsClosedImmersion (OldNodes.fast V h.apart (j.natAdd 11)) := c.closed _
  have hPQ : P ⊔ Q = ⊤ := by
    change (OldNodes.fast V h.apart (j.castAdd 11) ≫ seam a h).ker ⊔
      (OldNodes.fast V h.apart (j.natAdd 11) ≫ seam a h).ker = ⊤
    rw [ModifiedCentre.misses_iff, comap_comp, ProjectiveMarks.pull_kernel]
    exact (ModifiedCentre.misses_iff _ _).mp (c.separate hLabels)
  by_cases hp : oldEnd (j.castAdd 11) = i
  · have hq : oldEnd (j.natAdd 11) ≠ i :=
      fun he ↦ actual_bridge_old_ends_distinct j (hp.trans he.symm)
    have hAP : A ≤ P := old_vertex_le_label_ideal i _ hp
    have hAQ : A ⊔ Q = ⊤ := old_vertex_misses_label_ideal o i _ hq
    rw [ite_eq_left hp]
    exact hMeet.trans ((native_sup_inf_eq_sup_left_of_coprime A P Q hPQ hAQ).trans
      (sup_eq_right.mpr hAP))
  · by_cases hq : oldEnd (j.natAdd 11) = i
    · have hAP : A ⊔ P = ⊤ := old_vertex_misses_label_ideal o i _ hp
      have hAQ : A ≤ Q := old_vertex_le_label_ideal i _ hq
      rw [ite_eq_right hp, ite_eq_left hq]
      exact hMeet.trans (by
        rw [inf_comm]
        exact (native_sup_inf_eq_sup_left_of_coprime A Q P
          (by rw [sup_comm]; exact hPQ) hAP).trans (sup_eq_right.mpr hAQ))
    · have hAP : A ⊔ P = ⊤ := old_vertex_misses_label_ideal o i _ hp
      have hAQ : A ⊔ Q = ⊤ := old_vertex_misses_label_ideal o i _ hq
      rw [ite_eq_right hp, ite_eq_right hq]
      exact hMeet.trans ((native_sup_inf_eq_sup_left_of_coprime A P Q hPQ hAQ).trans hAP)

end
end EPI.Incidence.Coble.RulingPoint
