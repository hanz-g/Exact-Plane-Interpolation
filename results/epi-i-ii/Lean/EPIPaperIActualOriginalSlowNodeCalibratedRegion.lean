import EPIPaperIActualOriginalSlowNodeOldChart
import EPIPaperIActualChosenSlowPolar

/-! On the literal original physical slow node, expand its native old
chart's slow equation and retain the calibrated nonzero coefficient
in the same native affine ring and field-valued chart point. -/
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
open EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.PolynomialJet EPI.Leading
open EPI.Incidence.Image
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ BlowCenter.Surface W}
variable {P₀ : Fin 2 → Geometric K} {y : Input → PowerSeries K}

/- Exact slow old-face equation, read in the actual selected native
second chart. Keep its two coefficients rather than factoring at the
closed point. -/
omit [CharZero K] [IsAlgClosed K] in
theorem actual_original_slow_old_face_linear_equation (V : Cover T s) :
    let E := V.slow.first 0
    eqn E .old = onSurface E .old (E.layer 0) +
      verticalRatio E .old * onSurface E .old (E.layer 1) := by
  let E := V.slow.first 0
  have hDiv : divisor .old E =
      Polynomial.C (E.layer 0) + Polynomial.C (E.layer 1) * Polynomial.X := by
    rw [divisor,chartForm,Fin.sum_univ_two]
    simp [SeamFlat.exponent]
  calc
    _ = onFace .old E (Polynomial.C (E.layer 0) + Polynomial.C (E.layer 1) * Polynomial.X) :=
      congrArg (onFace .old E) hDiv
    _ = _ := by
      rw [map_add,map_mul]
      change onSurface E .old (E.layer 0) + onSurface E .old (E.layer 1) * verticalRatio E .old = _
      rw [mul_comm (onSurface E .old (E.layer 1))]

/-- Native region point at the actual same physical pair-zero node,
with the actual coefficient K and the literal selected polar values.
The carried three ideals stay on that same region. -/
theorem actual_original_slow_node_calibrated_old_region
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (l : Classified V P₀ y W) (hs : s ∈ sections v Cusp.slow) (b : Bool) :
    let u := SlowContacts.endVector (point e) b
    let z : Fin 2 → K := ![0,u 1 / u 0]
    let d := ProjectiveMarks.lifted a.family.changes
    let L := chooseAll d 0
    let p := entry d L 0
    let q := within L 0
    let E := V.slow.first 0
    let J := alphaActualSecondCenter V t
    let P := OldNodes.slow V h.apart b
    let k := onSurface E .old (E.layer 1)
    ∃ (r : Roof J (baseCentre E) p q) (C : Charts E)
      (φ : SeamFlat.Surface .old E →+* K) (x : SpecOf K ⟶ region r (C .old)),
      x ≫ toModification r (C .old) = P ≫ seam a h ∧
      x ≫ toFace r (C .old) = ofRing φ ∧
      φ.comp (onSurface E .old) = residue z ∧ φ (verticalRatio E .old) = 0 ∧
      φ k ≠ 0 ∧
      (match b with
      | false => 2 * (point e 0)^5 * (u 0 * φ k) = -(pairs (point e)^2)
      | true => u 0 * φ k = -1) ∧
      (oldIdeal a h).comap (toModification r (C .old)) =
        (principal (verticalRatio E .old)).comap (toFace r (C .old)) ∧
      (alphaActualSecondExceptionalIdeal V t).comap (toModification r (C .old)) =
        (principal (rad E .old)).comap (toFace r (C .old)) ∧
      (gentleStrict V t).comap (toModification r (C .old)) =
        (principal (eqn E .old)).comap (toFace r (C .old)) := by
  let u := SlowContacts.endVector (point e) b
  have hu : u 0 ≠ 0 := by
    cases b
    · norm_num [u,SlowContacts.endVector]
    · exact (opens e).top
  let z : Fin 2 → K := ![0,u 1 / u 0]
  have hRep : FastContacts.Represents u 0 z := by
    refine ⟨rfl,u 0,hu,?_⟩
    funext i
    fin_cases i
    · simp [PlaneBlowup.ray]
    · change u 1 = u 0 * (u 1 / u 0)
      exact (mul_div_cancel₀ _ hu).symm
  let E := V.slow.first 0
  let k := onSurface E .old (E.layer 1)
  obtain ⟨w,r,C,_,_,hRd,hO,hE,hD⟩ := actual_original_slow_node_old_chart_read a h b
  obtain ⟨φ,hφ,hφX,⟨x₀,_,hx₀,hxa⟩⟩ := hRd
  let x : SpecOf K ⟶ region r (C .old) := pullback.lift x₀ (ofRing φ) hxa
  have hxMod : x ≫ toModification r (C .old) = OldNodes.slow V h.apart b ≫ seam a h :=
    (pullback.lift_fst_assoc ..).trans hx₀
  have hxFace : x ≫ toFace r (C .old) = ofRing φ := pullback.lift_snd ..
  have hxR : φ (verticalRatio E .old) = 0 := hφX
  have hxK : φ k = eval z (SlowContacts.layers E 1) := RingHom.congr_fun hφ (E.layer 1)
  obtain ⟨c,_,hc,hK⟩ := CenterMeet.actual_chosen_slow_endpoint_polar l hs 0 z b hRep
  have huc : u 0 = c := by
    have h0 := congrFun hc 0
    simpa only [Pi.smul_apply,smul_eq_mul,PlaneBlowup.ray_eq,mul_one] using h0
  have hCal : match b with
      | false => 2 * (point e 0)^5 * (u 0 * φ k) = -(pairs (point e)^2)
      | true => u 0 * φ k = -1 := by
    cases b <;> rw [huc,hxK] <;> exact hK
  have hKn : φ k ≠ 0 := by
    intro hk
    cases b
    · have hn : -(pairs (point e)^2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (Cusp.pairs_ne e))
      apply hn
      exact hCal.symm.trans (by rw [hk,mul_zero,mul_zero])
    · have hn : -(1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      apply hn
      exact hCal.symm.trans (by rw [hk,mul_zero])
  exact ⟨r,C,φ,x,hxMod,hxFace,hφ,hxR,hKn,hCal,hO,hE,hD⟩

end
end EPI.Incidence.Coble.RulingPoint
