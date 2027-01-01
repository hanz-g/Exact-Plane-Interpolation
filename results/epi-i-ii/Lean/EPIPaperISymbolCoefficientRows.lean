import EPIPaperITopTrace

/-! Finite rows for the symbols of I, Lemma 3.1. At weight w the
coefficients of each plane monomial through order w suffice. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
open EPIPaperI.ActualInitialWeightIdeals

abbrev Rows (K : Type*) [Field K] (D : Div) (w : ℕ) :=
  CoeffCol D → Fin (w+1) → K

def packRows (K : Type*) [Field K] (D : Div) (w : ℕ) :
    (CoeffCol D → PowerSeries K) →ₗ[K] Rows K D w :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    (PowerSeries.coeff j.val).comp (LinearMap.proj i)

def restoreRows (K : Type*) [Field K] (D : Div) (w : ℕ) :
    Rows K D w →ₗ[K] (CoeffCol D → PowerSeries K) where
  toFun m i := PowerSeries.mk (fun j => if h : j < w+1 then m i ⟨j,h⟩ else 0)
  map_add' f g := by
    funext i
    ext j
    simp only [Pi.add_apply,PowerSeries.coeff_mk,map_add]
    split <;> simp
  map_smul' c g := by
    funext i
    ext j
    simp only [Pi.smul_apply,PowerSeries.coeff_mk,map_smul,RingHom.id_apply]
    split <;> simp

theorem rows_split (m : Rows K D w) : packRows K D w (restoreRows K D w m) = m := by
  funext i j
  change PowerSeries.coeff j.val
    (PowerSeries.mk fun k => if h : k < w+1 then m i ⟨k,h⟩ else 0) = m i j
  rw [PowerSeries.coeff_mk]
  split
  · rfl
  · omega

theorem rows_zero (z : CoeffCol D → PowerSeries K) :
    packRows K D w z = 0 ↔ ∃ r, z = (PowerSeries.X : PowerSeries K)^(w+1) • r := by
  constructor
  · intro h
    have e (i) : PowerSeries.X^(w+1) ∣ z i := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro j hj
      exact congrFun (congrFun h i) ⟨j,hj⟩
    choose r hr using e
    exact ⟨r,funext hr⟩
  · rintro ⟨r,rfl⟩
    funext i j
    exact PowerSeries.X_pow_dvd_iff.mp
      (show PowerSeries.X^(w+1) ∣ (PowerSeries.X : PowerSeries K)^(w+1) * r i from
        dvd_mul_right _ _) j.val j.isLt

def planeColumn (K : Type*) [Field K] (D : Div) :
    (CoeffCol D → PowerSeries K) →ₗ[K] coeffRing K where
  toFun z := Seam.unpack z
  map_add' a b := by simp [Seam.unpack,Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Seam.unpack,Pi.smul_apply, Finset.smul_sum, RingHom.id_apply,
      MvPolynomial.smul_monomial]

theorem column_power (z : CoeffCol D → PowerSeries K) (n : ℕ) :
    planeColumn K D ((PowerSeries.X : PowerSeries K)^n • z) = tau K ^ n * planeColumn K D z := by
  change Seam.unpack (PowerSeries.X^n • z) = tau K^n * Seam.unpack z
  simp only [Seam.unpack,Pi.smul_apply,tau,← map_pow,Finset.mul_sum,
    MvPolynomial.C_mul_monomial,smul_eq_mul]

def planeRows (K : Type*) [Field K] (D : Div) (w : ℕ) : Rows K D w →ₗ[K] coeffRing K :=
  (planeColumn K D).comp (restoreRows K D w)

theorem same_order {z z' : CoeffCol D → PowerSeries K}
    (h : packRows K D w z = packRows K D w z') :
    (∃ r, z - z' = (PowerSeries.X : PowerSeries K)^(w+1) • r) ∧
    ∀ (x : coeffRing K) (q : ℕ),
      planeColumn K D z - planeColumn K D z' ∈ initialWeightIdeal x (tau K) q (w+1) := by
  have e := (rows_zero (w := w) (z-z')).mp (by rw [map_sub,h,sub_self])
  refine ⟨e,?_⟩
  obtain ⟨r,er⟩ := e
  intro x q
  rw [← map_sub,er,column_power]
  apply Ideal.mul_mem_right
  simpa using monomial_mem_initialWeightIdeal x (tau K) q (w+1) 0 (w+1) (by omega)

end
end EPI.Incidence.Coble.TwoWeights
