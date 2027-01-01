import EPIPaperICentralAppend
import EPIPaperIMovingPlane

/-! An injective reading of the top sections respecting their last coefficient implies both comparison inequalities. No second map on the predecessor is needed. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals


attribute [local instance 2100] Field.toCommRing
open MvPolynomial hiding X C constantCoeff
variable {d n j m : ℕ}

open PlaneBlowup
variable {A : Div}

open EPI.Incidence.Coble.Germ EPI.Incidence.Coble.Cusp

namespace CentralJets
open MarkedCharts
variable {B T : Div} {z z' : TestRow A → K}

variable {H : Germ.Chart} {k : Ten × Fin 2} {M : Columns K}
  {W : Variables → PowerSeries K} {F : Coker v fast} {G : Coker v slow}


variable (X : Actual v fast f) (Y : Actual v slow s) (D : Div)
  (u : TestRow fast → K) (l : TestRow slow → K)
variable {ef es ts : ℤ} [Infinite K]

open EPI.MovingZero Filter LinearMap
open scoped Polynomial

variable {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {L : EPI.MovingZero.Frame K N (Coord f) a}

def Reads (X : Actual v fast f) (D : Div) (s : Bin K) (q p a c : ℕ)
    (L : EPI.MovingZero.Frame K N (Coord f) a) : Prop :=
  ∀ᶠ t in cofinite, ∃ (u : TestRow fast → K) (i : space X D s u q p a c a →ₗ[K] N),
    Function.Injective i ∧ ∀ w, w.val (Fin.last a) = multiplier f s c (L.π t (i w))

variable {X D}

omit [Infinite K] in
theorem Reads.reaches (m : Reads X D s q p a c L) (h : IsRelPrime f s) (ha : 0 < a) :
    Reached X D s q p a c L := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  filter_upwards [m] with t ht
  obtain ⟨u,i,hi,o⟩ := ht
  have z := multiplier_injective h c
  refine ⟨u,?_,?_⟩
  · rintro r ⟨w,hw,b⟩
    refine ⟨i ⟨w,hw⟩,z ?_⟩
    exact (o ⟨w,hw⟩).symm.trans b
  let l := previous X D s u q p (j+1) c j
  have g (w : space X D s u q p (j+1) c j) : i (l w) ∈ ker (L.π t) := by
    apply LinearMap.mem_ker.mpr
    apply z
    rw [← o,map_zero]
    change appendZero w.val (Fin.last (j+1)) = 0
    simp [appendZero]
  let b := (i.comp l).codRestrict (ker (L.π t)) g
  have y : Function.Injective b := fun _ _ e =>
    previous_injective X D s u q p _ c _ (hi (congrArg Subtype.val e))
  exact LinearMap.finrank_le_finrank_of_injective y

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
