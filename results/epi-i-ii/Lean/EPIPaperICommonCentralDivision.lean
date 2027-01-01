import EPIPaperICommonLinearDivision

/-! Both central tests on one linearly divided section of the blown up surface. No degree threshold for the residual. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D T A B : Div} {x y : coeffRing K} {q p a c w : ℕ}

open CentralJets Cusp Germ MarkedCharts

attribute [local instance 2100] Field.toCommRing
variable {v : Ten → K × K} {W : Variables → PowerSeries K} {f s : Bin K}
  {r : TestRow fast → K} {l : TestRow slow → K}

theorem divide_on_arc [Infinite K] (e : Function.Injective (centres (marksOf W)))
    (i : Function.Injective v) (X : Actual v fast f) (Y : Actual v slow s)
    (cop : IsRelPrime f s) (h : centres (marksOf W) = v)
    (fx : fibre K (fastOf W) = f) (sy : fibre K (slowOf W) = s)
    (xt : truncated fast (marksOf W) (q-1) (fastOf W))
    (yt : truncated slow (marksOf W) (p-1) (slowOf W))
    (hr : leadingClass v fast q (marksOf W) (fstEq W) = classOfRow v fast r)
    (hl : leadingClass v slow p (marksOf W) (sndEq W) = classOfRow v slow l)
    (d : 0 ≤ D.1) (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (F : finrank K (space X D s r q p a c (a-1)) = 0)
    (S : finrank K (space Y D f l p q c a (c-1)) = 0) :
    DividesInto e i D (TwoWeights.remainder D a c) f s a c
      (CentralJets.output X D s r q p a c) (CentralJets.output Y D f l p q c a) := by
  subst f s
  obtain ⟨U⟩ := markedCharts_exists hq h X xt
  obtain ⟨V⟩ := markedCharts_exists hp h Y yt
  obtain ⟨df,tf⟩ := central_read U rfl xt hr hq ha D (slowOf W) p c
  obtain ⟨ds,ts⟩ := central_read V rfl yt hl hp hc D (fastOf W) q a
  have u := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (df.trans_eq F))
  have z := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (ds.trans_eq S))
  obtain ⟨L,m,k⟩ := shared d h X Y cop hq hp ha hc u z
  refine linear_division e i X.nz Y.nz L m fun g => ?_
  exact ⟨(k g).1,tf (k g).2.1,ts (k g).2.2⟩

end
end EPI.Incidence.Coble.TwoWeights.Disk
