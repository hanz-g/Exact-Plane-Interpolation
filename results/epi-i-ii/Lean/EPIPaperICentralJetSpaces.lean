import EPIPaperILeadingJetReadback

/-! The finite coefficient space on the central curve, defined without
power series, trivializations, or choices of an arc. -/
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

abbrev chartEq (v : Ten → K × K) (A : Div) (f : R K) (l : Ten) (i : Fin 2) :=
  strict (v l) i (ordersOf A l) f

def trace (X : Actual v A f) (l : Ten) (i : Fin 2)
    (t : R K) (e : t = chartEq v A f l i) : Coord f →ₐ[K] Coord t :=
  Ideal.Quotient.liftₐ _ ((res _).comp (blowAlg (v l) i)) (by
    intro r h
    change res t (blow (v l) i r) = 0
    rw [res_zero,e]
    have u := map_dvd (blow (v l) i) (Ideal.mem_span_singleton.mp h)
    rw [strict_factor i (X.order l).1] at u
    exact dvd_trans (dvd_mul_left _ _) u)

def correction (z : TestRow A → K) (l : Ten) (i : Fin 2) : R K :=
  jetCorrection i (ordersOf A l) (fun j => z ⟨l,j⟩)

def localTest (X : Actual v A f) (D : Div) (l : Ten) (i : Fin 2)
    (t : R K) (e : t = chartEq v A f l i) (h : R K) (m : ℕ) :
    Submodule K (Fin (m+1) → Coord f) :=
  Submodule.comap (shiftMap (trace X l i t e) (res t (MvPolynomial.X 0 ^ ordersOf A l))
      (res t h) m)
    ((filtered (fun _ => Ideal.span ({res t (MvPolynomial.X 0 ^ ordersOf D l)} :
      Set (Coord t))) m).restrictScalars K)

def charts (X : Actual v A f) (D : Div) (z : TestRow A → K) (m : ℕ) :
    Submodule K (Fin (m+1) → Coord f) :=
  ⨅ (l : Ten) (i : Fin 2), localTest X D l i _ rfl (correction z l i) m

def space (X : Actual v A f) (D : Div) (s : R K) (z : TestRow A → K) (q p a c m : ℕ) :
    Submodule K (Fin (m+1) → Coord f) :=
  boundedFamily f D.1.toNat f.totalDegree m ⊓
    (filtered (profileIdeals (res f s) q p a c) m).restrictScalars K ⊓ charts X D z m

instance finite_space (X : Actual v A f) (D : Div) (s : R K) (z : TestRow A → K)
    (q p a c m : ℕ) : FiniteDimensional K (space X D s z q p a c m) := by
  have u : space X D s z q p a c m ≤ boundedFamily f D.1.toNat f.totalDegree m :=
    inf_le_left.trans inf_le_left
  exact FiniteDimensional.of_injective (Submodule.inclusion u) (Submodule.inclusion_injective u)

theorem recover
    (M : MarkedCharts v b A x q) (D : Div) (z : TestRow A → K) (m : ℕ)
    (u : ∀ l i, fibre K (M.error l i) = correction z l i) :
    M.regularRows D m = charts M.curve D z m := by
  apply iInf_congr
  intro l
  apply iInf_congr
  intro i
  have e : fibre K (localEq b A x l i) = chartEq v A (fibre K x) l i :=
    reduced_strict M.central _ _ _ _
  change localTest M.curve D l i _ e (fibre K (M.error l i)) m =
    localTest M.curve D l i _ rfl (correction z l i) m
  rw [u l i]
  exact (show ∀ t (et : t = chartEq v A (fibre K x) l i),
    localTest M.curve D l i t et (correction z l i) m =
    localTest M.curve D l i _ rfl (correction z l i) m from by rintro _ rfl; rfl) _ e

theorem cut_eq (w : CoeffCol A → PowerSeries K)
    (h : ∀ j, (PowerSeries.X : PowerSeries K)^q ∣ jetRows A b w j)
    (M : MarkedCharts v b A (Seam.unpack w) q) (D : Div) (y : coeffRing K) (p a c m : ℕ) :
    M.cut D y p a c m =
      space M.curve D (fibre K y) (PowerSeries.coeff q ∘ jetRows A b w) q p a c m := by
  have t := recover M D (PowerSeries.coeff q ∘ jetRows A b w) m (leading_row w h M)
  have u : (fibre K (Seam.unpack w)).totalDegree ≤ (Seam.unpack w).totalDegree :=
    degree_change (PowerSeries.constantCoeff (R := K)) (Seam.unpack w)
  have d := le_antisymm M.degree u
  rw [MarkedCharts.cut,space,t,d]

end CentralJets

end
end EPI.Incidence.Coble.TwoWeights
