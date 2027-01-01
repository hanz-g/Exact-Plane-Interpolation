import EPI.SeamFlatFiber

/-! The same principal open covers every regular point of either face. Vanishing of a common factor would force parallel residual gradients. -/
namespace EPI.Incidence.Coble.SeamFlat
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open Polynomial
variable {P Q D : Polynomial A} {J : A}

variable {S : Expansion K m} {z : Fin 2 → K}

theorem guard_exists (b : residualBase S ≠ 0) (l : residualRows S 0 ≠ 0) :
    ∃ d, Guard S d := by
  classical
  let : GCDMonoid (Bin K) := UniqueFactorizationMonoid.toGCDMonoid _
  let : GCDMonoid (Polynomial (Bin K)) := UniqueFactorizationMonoid.toGCDMonoid _
  refine ⟨gcd (residualBase S) (residualRows S 0),gcd_dvd_left _ _,gcd_dvd_right _ _,?_⟩
  intro i
  rw [divisor_spec]
  have t := test_gcd b (chartForm i (residualRows S)) (exponent i (0 : Fin (m+1)))
  rw [chart_coeff] at t
  cases i
  · rw [space_old]
    have u : (chartForm .old (residualRows S)).coeff 0 = residualRows S 0 :=
      chart_coeff .old _ 0
    exact test_times_X (u ▸ l : (chartForm .old (residualRows S)).coeff 0 ≠ 0) t
  rw [space_bridge]
  exact test_negative t

variable {d₀ : Bin K}

theorem Guard.avoids (l : Guard S d₀) (p : regular S z) : MvPolynomial.eval z d₀ ≠ 0 := by
  obtain ⟨a,u⟩ := l.base
  obtain ⟨b,v⟩ := l.leading
  intro w
  apply p.transverse
  · rw [u,map_mul,w,zero_mul]
  · rw [v,map_mul,w,zero_mul]
  rw [u,v]
  intro k j
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,w,zero_mul,zero_add]
  ring
end
end EPI.Incidence.Coble.SeamFlat
