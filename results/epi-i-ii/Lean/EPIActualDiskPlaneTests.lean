import EPIDiskIncidenceLimit
import EPIPaperICentralIncidenceBound

/-! The small plane test bounds each actual restriction image, for any representatives of both leading classes. -/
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
variable {v : Ten → K × K} [Infinite K]
variable {W : Variables → PowerSeries K} {f s : Bin K}
  {r : TestRow fast → K} {l : TestRow slow → K}

theorem plane_limit (e : Function.Injective (centres (marksOf W)))
    (X : Actual v fast f) (Y : Actual v slow s) (cop : IsRelPrime f s)
    (h : centres (marksOf W) = v)
    (fx : fibre K (fastOf W) = f) (sy : fibre K (slowOf W) = s)
    (xt : truncated fast (marksOf W) (q-1) (fastOf W))
    (yt : truncated slow (marksOf W) (p-1) (slowOf W))
    (hr : leadingClass v fast q (marksOf W) (fstEq W) = classOfRow v fast r)
    (hl : leadingClass v slow p (marksOf W) (sndEq W) = classOfRow v slow l)
    (d : 0 ≤ D.1) (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (wf : q*a ≤ w) (ws : p*c ≤ w) :
    finrank K (imageAt e D w) ≤ planeCount D v f s r l q p a c := by
  subst f s
  obtain ⟨U⟩ := markedCharts_exists hq h X xt
  obtain ⟨V⟩ := markedCharts_exists hp h Y yt
  let Z : TwoCharts v W q p := ⟨U,V,cop⟩
  rw [plane_eq D X Y,← of_jets Z
    (truncated_rows (A:=fast) (b:=marksOf W) (u:=fstEq W) hq xt) (truncated_rows (A:=slow) (b:=marksOf W) (u:=sndEq W) hp yt)
    r l hr hl D a c]
  exact system_limit e U V d cop hq hp ha hc (T:=TwoWeights.remainder D a c) rfl wf ws

end
end EPI.Incidence.Coble.TwoWeights.Disk
