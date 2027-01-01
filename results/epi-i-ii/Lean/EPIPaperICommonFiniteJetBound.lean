import EPIActualDiskCodimension
import EPIPaperICommonFiniteSymbols

/-! A single estimate for every thickening past both contact orders. The two tests can be enlarged independently. -/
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

open EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
variable {H : Germ.Chart} {k : Ten × Fin 2} {J : Columns K}
variable {U : Coker v fast} {V : Coker v slow}

open EPI.ActualNormalConnecting
open BinaryFrame (OnDivisor Wspace LineFrame target obey along)
attribute [local instance] overClosed




theorem compare_jets [Infinite K] (e : Function.Injective (centres (marksOf W)))
    (i : Function.Injective v) (X : Actual v fast f) (Y : Actual v slow s)
    (cop : IsRelPrime f s) (h : centres (marksOf W) = v)
    (fx : fibre K (fastOf W) = f) (sy : fibre K (slowOf W) = s)
    (xt : truncated fast (marksOf W) (q-1) (fastOf W))
    (yt : truncated slow (marksOf W) (p-1) (slowOf W))
    (hr : leadingClass v fast q (marksOf W) (fstEq W) = classOfRow v fast r)
    (hl : leadingClass v slow p (marksOf W) (sndEq W) = classOfRow v slow l)
    (d : 0 ≤ D.1) (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (wf : q*a ≤ w) (ws : p*c ≤ w) {d₁ d₂ : ℕ}
    (F : finrank K (space X D s r q p a c (a-1)) ≤ d₁)
    (S : finrank K (space Y D f l p q c a (c-1)) ≤ d₂)
    {P : Submodule K Γ(strict v (TwoWeights.remainder D a c),⊤)}
    (pass : constrained i (TwoWeights.remainder D a c) f s
      (CentralJets.output X D s r q p a c) (CentralJets.output Y D f l p q c a) ≤ P) :
    FiniteComparison e i D (TwoWeights.remainder D a c) f s a c w P d₁ d₂ := by
  subst f s
  obtain ⟨U⟩ := markedCharts_exists hq h X xt
  obtain ⟨V⟩ := markedCharts_exists hp h Y yt
  obtain ⟨df,tf⟩ := central_read U rfl xt hr hq ha D (slowOf W) p c
  obtain ⟨ds,ts⟩ := central_read V rfl yt hl hp hc D (fastOf W) q a
  refine compare_symbols e i h d X Y cop hq hp ha hc rfl wf ws
    (Nat.add_le_add (df.trans F) (ds.trans S)) ?_
  intro x hx
  exact pass ⟨tf hx.1,ts hx.2⟩

end
end EPI.Incidence.Coble.TwoWeights.Disk
