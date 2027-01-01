import EPI.SeamMomentsDetector

/-! Modulo any prime, unit differences force a permutation. The complementary product isolates a selected root in the original ring. -/
namespace EPI.Incidence.Coble.Moments
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastSmooth EPI.Incidence.Coble.FastContacts
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} [Fintype ι] {f g : ι → A} {a b : A} {x : Point K}
variable {e : FieldOfDefinition →+* K} {n : ℕ}

variable {I : Ideal A} {d x₀ : A}

def Distinct (f : ι → A) := ∀ i j, i ≠ j → IsUnit (f i - f j)
def Carries (f g : ι → A) := ∀ i, ∏ j, (g i - f j) = 0

omit [Fintype ι] in
theorem Distinct.affine (l : Distinct f) (h : IsUnit a) (b : A) :
    Distinct (fun i => a*f i+b) := by
  intro i j n
  rw [add_sub_add_right_eq_sub,← mul_sub]
  exact h.mul (l _ _ n)

theorem residual_permutation (k : I.IsPrime) (t : Distinct g) (r : Carries f g) :
    ∃ w : Equiv.Perm ι, ∀ i, g i - f (w i) ∈ I := by
  choose w h using fun i => inside k (r i)
  have y : Function.Injective w := by
    intro i j e
    by_contra n
    have a := I.sub_mem (h i) (h j)
    rw [e,sub_sub_sub_cancel_right] at a
    exact unit_outside k (t i j n) a
  exact ⟨Equiv.ofBijective w (Finite.injective_iff_bijective.mp y),h⟩

theorem isolate (k : I.IsPrime) (l : Distinct f)
    (h : ∏ i, (x₀ - f i) = 0) {j : ι} (p : x₀-f j ∈ I) :
    ∃ u, u ∉ I ∧ u*(x₀-f j) = 0 := by
  classical
  refine ⟨∏ i ∈ univ.erase j, (x₀-f i),?_,(prod_erase_mul _ (fun i => x₀-f i) (mem_univ j)).trans h⟩
  apply avoid_product k
  intro i m t
  have r := I.sub_mem p t
  rw [sub_sub_sub_cancel_left] at r
  exact unit_outside k (l i j (mem_erase.mp m).1) r
end
end EPI.Incidence.Coble.Moments
