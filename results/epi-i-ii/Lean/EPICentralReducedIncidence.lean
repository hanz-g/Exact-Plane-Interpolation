import EPICentralForcedTop
import EPIIncidenceRestriction
import EPIPaperICentralIncidenceBound

/-! Both restrictions use exactly one residual section. The two truncated
matrices recover the full incidence kernel, including its multiplicities. -/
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
variable (X : Actual v A f) (D : Div) (l : Ten) (i : Fin 2) (z : TestRow A → K)

variable {H : Germ.Chart} {k : Ten × Fin 2} {M : Columns K}
  {W : Variables → PowerSeries K} {F : Coker v fast} {G : Coker v slow}

variable [Infinite K]

def shortSpace (X : Actual v A f) (D : Div) (s : R K) (z : TestRow A → K)
    (h : ∀ l, Avoids v A f l) (q p a c : ℕ) :=
  boundedFamily f D.1.toNat f.totalDegree a ⊓
    (filtered (profileIdeals (res f s) q p a c) a).restrictScalars K ⊓
    LinearMap.ker (shortRows X D z h a)

theorem shortSpace_iff {B T : Div} (Y : Actual v B s) (e : D - (a • A + c • B) = T)
    (r : sections v T) (u : Fin (a+1) → Coord f)
    (t : u (Fin.last a) = multiplier f s c (restrictTo v f T r))
    (h : ∀ l, Avoids v A f l) :
    u ∈ shortSpace X D s z h q p a c ↔ u ∈ space X D s z q p a c a := by
  rw [shortSpace,space,Submodule.mem_inf,Submodule.mem_inf (p := _ ⊓ _) (q := charts _ _ _ _),
    LinearMap.mem_ker,short_iff X D z Y e r u t h]

variable (U : Actual v fast f) (V : Actual v slow s)
  (z : TestRow fast → K) (w : TestRow slow → K)
  (h : ∀ l, Avoids v fast f l) (b : ∀ l, Avoids v slow s l)

def shortCount (q p a c : ℕ) :=
  count v (remainder D a c) f s a c
    (shortSpace U D s z h q p a c) (shortSpace V D f w b p q c a)

theorem short_eq (q p a c : ℕ) :
    shortCount D U V z w h b q p a c = nullity U V D (remainder D a c) z w q p a c := by
  refine Matching.remove_forced _ _ _ _ _ _ _ ?_
  intro r x y e
  have r' : D - (c • slow + a • fast) = remainder D a c := by rw [add_comm,remainder]
  exact and_congr
    (shortSpace_iff U D z V rfl r x (congrArg Prod.fst e.symm) h)
    (shortSpace_iff V D w U r' r y (congrArg Prod.snd e.symm) b)

theorem short_bound (t : Adapted v f s H k M) (pr : Prime f) (sep : ¬ f ∣ s)
    (hq : 0 < q) (hp : 0 < p) (d : 0 ≤ D.1) (ha : 0 < a) (hc : 0 < c) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ shortCount D U V z w h b q p a c := by
  rw [short_eq]
  exact central_bound t U V pr sep z w hq hp d ha hc

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
