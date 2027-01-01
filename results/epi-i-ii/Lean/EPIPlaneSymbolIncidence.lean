import EPIPlaneSymbolLength
import EPICentralForcedTop
import EPIIncidenceRestriction
import EPIPaperICentralIncidenceBound

/-! On the matched residual the last jets vanish automatically.
The original coordinates work even in tangent directions. -/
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


theorem plane_tail {B T : Div} (Y : Actual v B s) (e : D - (a • A + c • B) = T)
    (r : sections v T) (u : Fin (a+1) → Coord f)
    (t : u (Fin.last a) = multiplier f s c (restrictTo v f T r)) :
    u (Fin.last a) ∈ jetIdeal f (v l) (depth A D l a) := by
  rw [t]
  change res f s ^ c * res f r.val ∈ _
  rw [← map_pow,← map_mul,jetIdeal_iff]
  refine ⟨0,?_⟩
  rw [mul_zero,sub_zero]
  apply Ideal.pow_le_pow_right (depth_le D l e)
  rw [pow_add,pow_mul]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Y.order l).1 c)
    (((mem_system _ _ _ _).mp r.property).2 l)

variable [Infinite K]

theorem plane_iff {B T : Div} (Y : Actual v B s) (e : D - (a • A + c • B) = T)
    (r : sections v T) (u : Fin (a+1) → Coord f)
    (t : u (Fin.last a) = multiplier f s c (restrictTo v f T r)) :
    planeRows v f D z a u = 0 ↔ u ∈ charts X D z a := by
  rw [charts_plane X D z,planeTests,Submodule.mem_iInf]
  change _ ↔ ∀ l, ∀ j : Fin (a+1), translateAt v f z l a u j ∈ jetIdeal f (v l) (depth A D l j)
  constructor
  · intro h l j
    refine Fin.lastCases ?_ (fun i => Ideal.Quotient.eq_zero_iff_mem.mp <| congrFun (congrFun h l) i) j
    change shift 1 (res f (representative v z l)) u (Fin.last a) ∈ jetIdeal f (v l) (depth A D l a)
    rw [shift_last,one_pow,mul_one]
    exact plane_tail D l Y e r u t
  · intro h
    funext l j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h l j.castSucc)

def planeSpace (v : Ten → K × K) (f : Bin K) (D : Div) (s : R K) (z : TestRow A → K)
    (q p a c : ℕ) :=
  boundedFamily f D.1.toNat f.totalDegree a ⊓
    (filtered (profileIdeals (res f s) q p a c) a).restrictScalars K ⊓
    LinearMap.ker (planeRows v f D z a)

theorem planeSpace_iff {B T : Div} (Y : Actual v B s) (e : D - (a • A + c • B) = T)
    (r : sections v T) (u : Fin (a+1) → Coord f)
    (t : u (Fin.last a) = multiplier f s c (restrictTo v f T r)) :
    u ∈ planeSpace v f D s z q p a c ↔ u ∈ space X D s z q p a c a := by
  rw [planeSpace,space,Submodule.mem_inf,Submodule.mem_inf (p := _ ⊓ _) (q := charts _ _ _ _),
    LinearMap.mem_ker,plane_iff X D z Y e r u t]

variable (U : Actual v fast f) (V : Actual v slow s)
  (z : TestRow fast → K) (w : TestRow slow → K)

def planeCount (v : Ten → K × K) (f s : Bin K) (z : TestRow fast → K)
    (w : TestRow slow → K) (q p a c : ℕ) :=
  count v (remainder D a c) f s a c
    (planeSpace v f D s z q p a c) (planeSpace v s D f w p q c a)

theorem plane_eq (q p a c : ℕ) :
    planeCount D v f s z w q p a c = nullity U V D (remainder D a c) z w q p a c := by
  refine Matching.remove_forced _ _ _ _ _ _ _ ?_
  intro r x y e
  have r' : D - (c • slow + a • fast) = remainder D a c := by rw [add_comm,remainder]
  exact and_congr
    (planeSpace_iff U D z V rfl r x (congrArg Prod.fst e.symm))
    (planeSpace_iff V D w U r' r y (congrArg Prod.snd e.symm))

include U V in
theorem plane_bound (t : Adapted v f s H k M) (pr : Prime f) (sep : ¬ f ∣ s)
    (hq : 0 < q) (hp : 0 < p) (d : 0 ≤ D.1) (ha : 0 < a) (hc : 0 < c) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ planeCount D v f s z w q p a c := by
  rw [plane_eq D U V]
  exact central_bound t U V pr sep z w hq hp d ha hc

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
