import EPIPaperIIncidenceNullity

/-! A single homogeneous linear system. Its unknowns are a residual
polynomial and two full arrays of curve coefficients. No quotient
space, image or predecessor enters the matrix. -/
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
variable {T B : Div} {j : ℤ}
variable (U : MarkedCharts v b A x q) (V : MarkedCharts v b B y p)

open LinearMap MarkedCharts

def weightedTrace (v : Ten → K × K) (T : Div) (f s : R K) (a c : ℕ) :=
  ((multiplier f s c).comp (restrictTo v f T)).prod
    ((multiplier s f a).comp (restrictTo v s T))

def system (U : MarkedCharts v b A x q) (V : MarkedCharts v b B y p) (D T : Div) (a c : ℕ) :=
  difference (weightedTrace v T (fibre K x) (fibre K y) a c)
    ((U.project D y p a c a).prodMap (V.project D x q c a c))

theorem compatible_traces (D T : Div) (a c : ℕ) :
    (range ((U.project D y p a c a).prodMap (V.project D x q c a c))).comap
      (weightedTrace v T (fibre K x) (fibre K y) a c) =
    both v T (fibre K x) (fibre K y) (U.image D y p a c) (V.image D x q c a) := by
  rw [range_prodMap,project,project,range_domRestrict,range_domRestrict]
  rfl

theorem system_dimension (D T : Div) (ha : 0 < a) (hc : 0 < c) :
    finrank K (ker (system U V D T a c)) =
    finrank K (both v T (fibre K x) (fibre K y) (U.image D y p a c) (V.image D x q c a)) +
      (finrank K (U.cut D y p a c (a-1)) + finrank K (V.cut D x q c a (c-1))) := by
  rw [system,lifting_dimension,compatible_traces,kernel_product,
    U.ker_dimension _ _ _ _ ha,V.ker_dimension _ _ _ _ hc]

theorem system_bound [Infinite K] (d : 0 ≤ D.1) (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (t : D - (a • A + c • B) = T) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ finrank K (ker (system U V D T a c)) := by
  have n : max (q*a) (p*c) ≤ max (q*a) (p*c)-1+1 := by omega
  obtain ⟨l,u⟩ := cut_defect U V d cop hq hp ha hc t (max_le_iff.mp n).1 (max_le_iff.mp n).2
  rw [system_dimension U V D T ha hc]
  exact l.trans u

theorem system_exact [Infinite K] (d : 0 ≤ D.1) (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (t : D - (a • A + c • B) = T)
    (l : finrank K (ker (system U V D T a c)) ≤ (euler D).toNat) :
    genericDim (ordersOf D) (D.1.toNat+1) = tri (D.1.toNat+1) - jetLength (ordersOf D) ∧
    PrimeTest (ordersOf D) (D.1.toNat+1) := by
  have e := (system_bound U V d cop hq hp ha hc t).trans l
  exact upper_exact d (by omega)

end
end EPI.Incidence.Coble.TwoWeights
