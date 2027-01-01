import EPIPaperICommonLiftChosenVelocity
import EPIPaperICommonOneDividedSection

/-! The literal low jets of any lift of the central polynomial to the dual numbers recover its velocity class. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Marked hiding X
open Transverse EPI.Incidence.Coble.Normal MarkedSlice EPI.Incidence.Coble.Smoothing
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Seam Cusp CentralJets Image Deform
open EPI.PolynomialJet MvPolynomial
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div}
  {f : Bin K} (w : Motion K) (F : Bin (D K))


def motionRow (v : Ten → K × K) (a : Div) (w : Motion K) (F : Bin (D K)) :
    TestRow a → K :=
  fun j => (Smoothing.tests a (movingSites v w) F j).snd

theorem motion_class (r : MvPolynomial.map (residue K) F = f)
    (t : F.totalDegree ≤ a.1.toNat) :
    classOfRow v a (motionRow v a w F) = differential v a f w := by
  have z : Realize v a f w (motionRow v a w F) := by
    refine ⟨(dual K F).snd,(dual_degree _).trans t,?_⟩
    funext j
    have k := tests_read (movingSites v w) a F j
    rw [show reducedSites (movingSites v w) = v from rfl,r,moving_velocity] at k
    exact k.symm
  exact z.obstruct.symm

theorem jets_exact (r : MvPolynomial.map (residue K) F = f) (h : f ∈ sections v a)
    (j : TestRow a) :
    Smoothing.tests a (movingSites v w) F j =
      DualNumber.eps * liftK K (motionRow v a w F j) := by
  have b := tests_map (residue K) a (movingSites v w) F
  rw [r] at b
  have z : (Smoothing.tests a (movingSites v w) F j).fst = 0 :=
    (congrFun b j).trans (congrFun (tests_zero h) j)
  apply TrivSqZeroExt.ext
  · change _ = 0 * _
    rwa [zero_mul]
  change motionRow v a w F j = 0 * _ + 1 * _
  rw [zero_mul,zero_add,one_mul]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.Lift
