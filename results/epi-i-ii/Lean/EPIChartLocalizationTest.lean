import EPIMovingChartExactTest
import EPIFirstOrderPlaneEquation

/-! One localized affine chart per point suffices for the entire
first-order plane obstruction over the dual numbers. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open Smoothing hiding ray
open Bridge Seam PlaneBlowup EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
open EPIShared.ActualAtSitesMatrix
variable {A : Type*} [CommRing A] {m : ℕ}

theorem localized_dvd {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
    (U : Submonoid R) [IsLocalization U S] {x y : R} (h : ∀ c ∈ U, IsCoprime x c) :
    algebraMap R S x ^ m ∣ algebraMap R S y ↔ x ^ m ∣ y := by
  rw [← map_pow]
  refine ⟨?_,map_dvd _⟩
  rintro ⟨g,hg⟩
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj U g
  have t : algebraMap R S (y * b.val) = algebraMap R S (x ^ m * a) := by
    rw [map_mul,map_mul,hg,mul_assoc,e]
  obtain ⟨c,hc⟩ := (IsLocalization.eq_iff_exists U S).mp t
  apply (h _ c.property).pow_left.dvd_of_dvd_mul_left
  apply (h _ b.property).pow_left.dvd_of_dvd_mul_right
  rw [mul_assoc,hc]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem chart_localized_iff {q : Bin A} (S : Type*) [CommRing S] [Algebra (Bin A) S]
    [IsLocalization.Away q S] (h : IsCoprime (X 0) q)
    (z : A × A) (i : Fin 2) (g : Bin A) :
    algebraMap (Bin A) S (X 0) ^ m ∣ algebraMap (Bin A) S (moving z i g) ↔ OnChart z i m g := by
  rw [onChart_iff]
  apply localized_dvd S (Submonoid.powers q)
  rintro _ ⟨n,rfl⟩
  exact h.pow_right

open Transverse EPI.Incidence.Coble.Normal
variable {K : Type*} [Field K] {v : Ten → K × K} {f : Bin K} {a : Div} {w : Motion K}

theorem lift_on_charts (h : f ∈ sections v a) (i : Ten → Fin 2) :
    Normal.Lift v a f w ↔
      ∃ F : Bin (D K), F.totalDegree ≤ a.1.toNat ∧
        MvPolynomial.map (residue K) F = f ∧
        ∀ l : Ten, OnChart (movingSites v w l) (i l) (ordersOf a l) F := by
  rw [← plane_lift_iff h]
  exact exists_congr fun F => and_congr_right fun _ =>
    and_congr_right fun _ => tests_on_chart a _ F i

end
end EPI.Incidence.Coble.TwoWeights
