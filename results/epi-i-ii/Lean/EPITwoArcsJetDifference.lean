import EPITwoArcsDualNumber

/-! The difference of the two order-n obstructions is the first-order
obstruction of the difference motion. No lower derivatives occur. -/
namespace EPI.Incidence.Coble.ArcDifference
open EPI.Incidence.Marked hiding X
open Transverse PowerSeries Cusp Seam Smoothing FastCurve Germ
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal MarkedSlice
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] {n : ℕ} {a : Div}
variable {v : Ten → K × K} {f : Bin K}

theorem dual_column (b : Ten → D K × D K) (z : CoeffCol a → D K)
    (hb : reducedSites b = v) (hz : MvPolynomial.map (residue K) (Seam.unpack z) = f) :
    differential v a f (velocity b) =
      (LinearMap.range (Normal.matrix v a).mulVecLin).mkQ (fun j => (jetRows a b z j).snd) := by
  apply Realize.obstruct
  refine ⟨_,(dual_degree (Seam.unpack z)).trans (unpack_le z),?_⟩
  funext j
  have h := tests_read b a (Seam.unpack z) j
  rw [hb,hz] at h
  exact h.symm

theorem column_map (ρ : pairs K n →+* PowerSeries K)
    (b : Ten → pairs K n × pairs K n) (z : CoeffCol a → pairs K n) :
    leadingClass v a n (reduceMarks ρ b) (ρ ∘ z) =
      (LinearMap.range (Normal.matrix v a).mulVecLin).mkQ
        (fun j => coeff n (ρ (jetRows a b z j))) := by
  rw [leadingClass,← jetRows_map]
  rfl

theorem difference (hn : 0 < n)
    (b : Ten → pairs K n × pairs K n) (z : CoeffCol a → pairs K n)
    (hb : reduceMarks constantCoeff (reduceMarks (left K n) b) = v)
    (hz : Seam.unpack (constantCoeff ∘ left K n ∘ z) = f) :
    leadingClass v a n (reduceMarks (right K n) b) (right K n ∘ z) -
      leadingClass v a n (reduceMarks (left K n) b) (left K n ∘ z) =
        differential v a f (velocity (reduceMarks (tangent K hn) b)) := by
  have h : MvPolynomial.map (residue K) (Seam.unpack (tangent K hn ∘ z)) = f := by
    rw [unpack_map]
    exact hz
  rw [column_map,column_map,← map_sub,dual_column (a:=a)
    (reduceMarks (tangent K hn) b) (tangent K hn ∘ z) hb h,← jetRows_map]
  apply congrArg
  funext j
  exact (map_sub (coeff n) (right K n (jetRows a b z j)) (left K n (jetRows a b z j))).symm

end
end EPI.Incidence.Coble.ArcDifference
