import EPIPaperIJetStrictTransform

/-! Degree control at infinity. Removing a multiple of the moving
equation can be done without increasing the plane degree, provided
the equation has full degree on the central fibre. -/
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
open MvPolynomial hiding X C
variable {d n j m : ℕ}

def FitsDegree {A : Type*} [CommRing A] (d b : ℕ) (g : Bin A) : Prop :=
  g = 0 ∨ g.totalDegree + b ≤ d

theorem degree_change {A B : Type*} [CommRing A] [CommRing B] (σ : A →+* B)
    (g : Bin A) : (MvPolynomial.map σ g).totalDegree ≤ g.totalDegree :=
  Finset.sup_mono (support_map_subset σ g)

theorem degree_power (h : f ≠ 0) (n : ℕ) :
    (f^n).totalDegree = n*f.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero _ h) h,ih,Nat.succ_mul]

theorem lift_degree {A : Type u} [CommRing A] [IsDomain A] {x g t : Bin A}
    (σ : A →+* K) (ι : K →+* A) (hι : ∀ k, σ (ι k) = k)
    (P : Parameter (MvPolynomial.map σ) t) (hx : MvPolynomial.map σ x ≠ 0) (dx : x.totalDegree ≤ (MvPolynomial.map σ x).totalDegree)
    (dg : g.totalDegree ≤ d) (h : MvPolynomial.map σ x ^ n ∣ MvPolynomial.map σ g) :
    ∃ a u : Bin A, FitsDegree d (n * x.totalDegree) a ∧
      u.totalDegree ≤ d ∧ g = a*x^n + t*u := by
  obtain ⟨b,hb⟩ := h
  let a := MvPolynomial.map ι b
  have ha : MvPolynomial.map σ a = b := by
    ext e
    rw [show a = MvPolynomial.map ι b from rfl, MvPolynomial.coeff_map,
      MvPolynomial.coeff_map,hι]
  have l : FitsDegree d (n*x.totalDegree) a := by
    by_cases e : b = 0
    · exact .inl (by rw [show a = MvPolynomial.map ι b from rfl,e,map_zero])
    have t := (degree_change σ g).trans dg
    change (MvPolynomial.map σ g).totalDegree ≤ d at t
    rw [hb,totalDegree_mul_of_isDomain (pow_ne_zero _ hx) e,degree_power hx] at t
    exact .inr ((Nat.add_le_add (degree_change ι b) (Nat.mul_le_mul_left n dx)).trans
      ((Nat.add_comm ..).le.trans t))
  obtain ⟨u,e⟩ := P.ker (g-a*x^n) (by
    rw [map_sub,map_mul,map_pow,ha,hb,mul_comm,sub_self])
  refine ⟨a,u,l,?_,sub_eq_iff_eq_add'.mp e⟩
  by_cases v : u = 0
  · simp [v]
  have t : (a*x^n).totalDegree ≤ d := by
    rcases l with e|e
    · simp [e]
    exact (totalDegree_mul ..).trans
      ((Nat.add_le_add_left (totalDegree_pow x n) _).trans e)
  have y := (totalDegree_sub ..).trans (max_le dg t)
  rw [e,totalDegree_mul_of_isDomain P.ne v] at y
  omega

end
end EPI.Incidence.Coble.TwoWeights
