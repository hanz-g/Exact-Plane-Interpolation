import EPIPaperITruncatedJetSpace
import BiranIIRestriction

/-! The number of independent constant terms is the difference
of two adjacent nullities, not the nullity on a single thickening. -/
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
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals

def prepend (K : Type*) [Field K] (D : Div) (w : ℕ) : Rows K D w →ₗ[K] Rows K D (w+1) where
  toFun z i := Fin.cases 0 (z i)
  map_add' x y := by
    funext i j
    cases j using Fin.cases <;> simp
  map_smul' c x := by
    funext i j
    cases j using Fin.cases <;> simp

theorem prepend_pack (z : CoeffCol D → PowerSeries K) (w : ℕ) :
    prepend K D w (packRows K D w z) = packRows K D (w+1) ((PowerSeries.X : PowerSeries K) • z) := by
  funext i j
  cases j using Fin.cases with
  | zero => exact (PowerSeries.coeff_zero_X_mul (z i)).symm
  | succ j => exact (PowerSeries.coeff_succ_X_mul j.val (z i)).symm

theorem prepend_injective (K : Type*) [Field K] (D : Div) (w : ℕ) :
    Function.Injective (prepend K D w) := by
  intro x y e
  funext i j
  exact congrFun (congrFun e i) j.succ

theorem residue_vanish (z : CoeffCol D → PowerSeries K) (w : ℕ) :
    residueRows K D w (packRows K D w z) = 0 ↔
      ∃ r : CoeffCol D → PowerSeries K, z = (PowerSeries.X : PowerSeries K) • r := by
  rw [read_residue,central_value]
  constructor
  · intro h
    have l : constantCoeff ∘ z = 0 := by
      rw [← Seam.pack_unpack (constantCoeff ∘ z),h]
      funext i
      simp [Seam.pack]
    have e (i) : PowerSeries.X ∣ z i := PowerSeries.X_dvd_iff.mpr (congrFun l i)
    choose r hr using e
    exact ⟨r,funext hr⟩
  · rintro ⟨r,rfl⟩
    have e : constantCoeff ∘ ((PowerSeries.X : PowerSeries K) • r) = 0 := by
      funext i
      exact PowerSeries.X_dvd_iff.mp (dvd_mul_right _ _)
    rw [e]
    simp [Seam.unpack]

theorem kernel_step (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :
    jetSpace D b (w+1) ⊓ LinearMap.ker (residueRows K D (w+1)) =
      (jetSpace D b w).map (prepend K D w) := by
  ext m
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,h⟩
    obtain ⟨r,rfl⟩ := (residue_vanish z _).mp (LinearMap.mem_ker.mp h)
    have e : r ∈ approxSpace D b w := (approx_cancel r).mp hz
    exact ⟨_, ⟨r,e,rfl⟩,prepend_pack r w⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rw [prepend_pack]
    have e : (PowerSeries.X : PowerSeries K) • z ∈ approxSpace D b (w+1) := (approx_cancel z).mpr hz
    exact ⟨⟨_,e,rfl⟩,LinearMap.mem_ker.mpr ((residue_vanish _ _).mpr ⟨z,rfl⟩)⟩

theorem adjacent_nullities (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :
    finrank K (residues D b (w+1)) + finrank K (jetSpace D b w) =
      finrank K (jetSpace D b (w+1)) := by
  have h := BiranII.image_kernel (residueRows K D (w+1)) (jetSpace D b (w+1))
  rw [kernel_step, ← (Submodule.equivMapOfInjective _ (prepend_injective K D w)
      (jetSpace D b w)).finrank_eq] at h
  exact h

def increment (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :=
  finrank K (jetSpace D b (w+1)) - finrank K (jetSpace D b w)

theorem increment_eq (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :
    increment D b w = finrank K (residues D b (w+1)) := by
  unfold increment
  rw [← adjacent_nullities,Nat.add_sub_cancel]

theorem increment_bounds (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ increment D b (w+1) ∧
    increment D b (w+1) ≤ increment D b w := by
  rw [increment_eq, increment_eq]
  exact ⟨lower_approx _ _ _, Submodule.finrank_mono (residues_mono (Nat.le_succ _))⟩

end
end EPI.Incidence.Coble.TwoWeights
