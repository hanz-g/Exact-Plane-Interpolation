import EPIEllipticHomogeneousReindexedTest
import EPIEllipticBinaryAdjugateJets

/-! After scalar division the row inequalities imply the binary jet bound in every fibre chart through the distinguished zero. -/
namespace EPI.Elliptic.Homogeneous
noncomputable section
set_option autoImplicit false
open Finset
variable {S R : Type*} [CommRing S] [CommRing R] {n m : ℕ}

open EPI.Incidence.Coble.TwoWeights
variable {K : Type*} [Field K]
local notation "P₀" => PowerSeries K

open PowerSeries
local notation "P₁" => PowerSeries (PowerSeries K)
variable {T V : Fin (n+1) → PowerSeries K} {l r L R' δ : PowerSeries K}


theorem apply_rows (a : ∀ i, changeBasis L R' (-l) (-r) T i = δ^n * V i)
    (φ : P₀ →+* R) (x y : R) :
    φ δ ^ n * form φ V x y =
      ∑ j ∈ range (n+1), ((φ L-φ l)*x + (φ R'-φ r)*y)^(n-j) *
        (-(φ l*x + φ r*y))^j * φ (rowAt T j) := by
  rw [← form_rows,form,form,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [a,map_mul,map_pow]
  ring

theorem jets {s : ℕ → ℤ} (b : Stair n s)
    (f : Scalar.test X 1 (fun i => (s (n-i)).toNat) T)
    (d : δ ∣ X) (e : X ∣ L-l) (g : X ∣ R'-r)
    (a : ∀ i, changeBasis L R' (-l) (-r) T i = δ^n * V i)
    (x y : P₁) (o : constantCoeff (constantCoeff (C l*x+C r*y)) = 0) :
    FlatJet n s (fun i => coeff i (form C V x y)) := by
  have t : δ ≠ 0 := by
    intro h
    rw [h,zero_dvd_iff] at d
    exact X_ne_zero d
  have v : C X ∣ (C L-C l)*x + (C R'-C r)*y := by
    rw [← map_sub,← map_sub]
    exact dvd_add (dvd_mul_of_dvd_left (map_dvd C e) _) (dvd_mul_of_dvd_left (map_dvd C g) _)
  exact Binary.adjugate_parameter b (by rw [map_neg,map_neg,o,neg_zero]) t d v
    (row_order f) (apply_rows a C x y)

end
end EPI.Elliptic.Homogeneous
