import EPIArcOrderCorrection
import EPIPaperIConcreteLinkedArcs

/-! The two leading classes on one arc are determined by lifting one step further. -/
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

open TwoWeights
variable {s : Bin K} {H : Germ.Chart} {k : Ten × Fin 2} {M : Columns K} {q p : ℕ}
  {W : Variables → PowerSeries K} {F : Coker v fast} {G : Coker v slow}

def fastTest (W : Variables → PowerSeries K) (q : ℕ) (w : Motion K) : Prop :=
  Repairs (a:=fast) q (back q (marksOf W) w) (fstEq W)

def slowTest (W : Variables → PowerSeries K) (p : ℕ) (w : Motion K) : Prop :=
  Repairs (a:=slow) p (back p (marksOf W) w) (sndEq W)

theorem detect (m : Adapted v f s H k M)
    (o : ContactOrders v f s H k M q p F G W) (hq : 0 < q) (hp : 0 < p) (w : Motion K) :
    (fastTest W q w ↔ differential v fast f w = F) ∧
    (slowTest W p w ↔ differential v slow s w = G) := by
  obtain ⟨x,y,u,r⟩ := specialize_equations m o
  unfold fibre fastOf at x
  unfold fibre slowOf at y
  rw [unpack_map] at x y
  obtain ⟨e,t⟩ := o.2.2.2.2
  unfold fastTest slowTest
  rw [correct (a:=fast) (z:=fstEq W) hq (b:=marksOf W) o.2.1.1 x u,
    correct (a:=slow) (z:=sndEq W) hp (b:=marksOf W) o.2.1.1 y r,e,t]
  exact ⟨eq_comm,eq_comm⟩

end
end EPI.Incidence.Coble.ArcDifference
