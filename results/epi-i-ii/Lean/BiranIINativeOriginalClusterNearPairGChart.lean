import BiranIINativeOriginalClusterNearRegularity
import BiranIINativeOriginalMovingDirectionWeightedPrincipalFrame
import EPIPaperICobleSecondOldRatioQuotient
import EPIPaperICobleSecondOldPunctureClosure

/-! Exact local strict/total factorization for the pair of original
selected near-direction parameters (g,r) on the native second
degree-one Rees chart. All native ratio presentation and puncture
closure theorems are reused from the already checked A modules.
This identifies the local pair model; identification of the
whole second marked centre with this pair on the given open is
a separate geometric input. -/
namespace BiranII.NativeOriginalClusterNearPairGChart
open BiranII EPIOneMarkedRees
open EPI.Incidence.Coble.PlaneBlowup
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.NativeOriginalClusterNearRegularPair
open EPIPaperI.CobleSecondBlowupChart
open scoped Polynomial
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

private theorem pair_g_chart_factor
    {A : Type u} [CommRing A] [IsDomain A] (r g : A)
    (hr : r ≠ 0) (hg : g ≠ 0)
    (hreg : ∀ x : A, g*x ∈ Ideal.span ({r} : Set A) →
      x ∈ Ideal.span ({r} : Set A)) :
    let I := seamPairIdeal g r
    let tg := seamPairFirstIndex g r hg
    let tr := seamPairSecondIndex g r hr
    let B := actualReesChart I tg
    let T := Ideal.span ({algebraMap A B r} : Set B)
    let S := Ideal.span ({reesChartRatio I tg tr} : Set B)
    let H := nativeExceptionalIdeal I tg
    (nativeSecondOldPunctureRingHom I tg tr).ker = S ∧ T = H*S := by
  let I := seamPairIdeal g r
  let tg := seamPairFirstIndex g r hg
  let tr := seamPairSecondIndex g r hr
  let B := actualReesChart I tg
  let T : Ideal B := Ideal.span {algebraMap A B r}
  let S : Ideal B := Ideal.span {reesChartRatio I tg tr}
  let H : Ideal B := nativeExceptionalIdeal I tg
  have hRev : ∀ x : A, r*x ∈ Ideal.span ({g} : Set A) →
      x ∈ Ideal.span ({g} : Set A) :=
    tau_regular_mod_seam r g hr hreg
  let E : (A[X] ⧸ seamRelationIdeal g r) ≃+* B :=
    seamPairQuotientNativeEquiv g r hg hRev
  have hC (x : A) : E (Ideal.Quotient.mk _ (Polynomial.C x)) = algebraMap A B x := by
    let L := Localization.Away g
    let J : Subalgebra A L := seamPairAdjoin g r
    let q : B ≃ₐ[A] J := seamPairChartToAdjoin g r
    apply q.injective
    apply Subtype.ext
    have hc : seamEval g r (Polynomial.C x) = algebraMap A L x :=
      Polynomial.aeval_C _ x
    have hq : q (algebraMap A B x) = algebraMap A J x := q.commutes x
    have hk : (q (algebraMap A B x) : L) = algebraMap A L x :=
      congrArg (fun z : J => (z : L)) hq
    exact (seamPairQuotientNativeEquiv_mk_val g r hg hRev (Polynomial.C x)).trans
      (hc.trans hk.symm)
  have hX : E (Ideal.Quotient.mk _ (Polynomial.X : A[X])) = reesChartRatio I tg tr :=
    seamNativeQuotient_mkX g r hg hr hRev
  obtain ⟨F,hF⟩ := nativeSecondOldRatioQuotient_overCut I tg tr E hC hX
  have hOld : (nativeSecondOldPunctureRingHom I tg tr).ker = S :=
    nativeSecondOldPuncture_closureKer I tg tr hreg F hF
  have hProd : T = H*S := by
    change Ideal.span ({algebraMap A B r} : Set B) =
      Ideal.span ({algebraMap A B g} : Set B) *
        Ideal.span ({reesChartRatio I tg tr} : Set B)
    exact (congrArg (fun z : B => Ideal.span ({z} : Set B))
      (cobleSecondNativeChart_ratio_relation I tg tr).symm).trans
      (Ideal.span_singleton_mul_span_singleton _ _).symm
  exact ⟨hOld,hProd⟩


/-- Original same selected pivot, separator, and direction slope.
On the native g-chart of the actual radius/shifted-slope pair its
coefficient-zero puncture has exactly the ratio-zero closure, and
its total coefficient ideal is the product of the exceptional
ideal and that strict ideal. There are no extra regularity
premises besides the already chosen base separator. -/
theorem actual_original_selected_near_pair_g_chart_factor
    (p : k × k) (i : Fin 2) (s : R k) (t : k)
    (hs : MvPolynomial.eval (markCoordinate p) s ≠ 0) :
    let A := NativeSelectedCutRing p i s
    let c := localizedDirectionCoefficient p i (nativeCoeff p i s)
    let r : A := c (radial p i)
    let g : A := c (nativeNearSlopeShift p i t)
    ∃ (hr : r ≠ 0) (hg : g ≠ 0),
      let I := seamPairIdeal g r
      let tg := seamPairFirstIndex g r hg
      let tr := seamPairSecondIndex g r hr
      let B := actualReesChart I tg
      let T := Ideal.span ({algebraMap A B r} : Set B)
      let S := Ideal.span ({reesChartRatio I tg tr} : Set B)
      let H := nativeExceptionalIdeal I tg
      (nativeSecondOldPunctureRingHom I tg tr).ker = S ∧ T = H*S := by
  let A := NativeSelectedCutRing p i s
  let c : NativeChart p i →+* A := localizedDirectionCoefficient p i (nativeCoeff p i s)
  let r : A := c (radial p i)
  let g : A := c (nativeNearSlopeShift p i t)
  have hs0 : s ≠ 0 := by
    intro h
    exact hs ((congrArg (MvPolynomial.eval (markCoordinate p)) h).trans (map_zero _))
  have hr : r ≠ 0 := actual_native_selected_cut_radius_nonzero p i s hs0
  have hReg : (Ideal.span ({r} : Set A)).IsPrime ∧ g ∉ Ideal.span ({r} : Set A) ∧
      (∀ x : A, g*x ∈ Ideal.span ({r} : Set A) → x ∈ Ideal.span ({r} : Set A)) :=
    actual_native_localized_near_direction_regular p i s t hs
  have hg : g ≠ 0 := by
    intro h
    apply hReg.2.1
    rw [h]
    exact Ideal.zero_mem _
  exact ⟨hr,hg,@pair_g_chart_factor A inferInstance (actual_native_selected_cut_domain p i s hs0)
    r g hr hg hReg.2.2⟩

end
end BiranII.NativeOriginalClusterNearPairGChart
