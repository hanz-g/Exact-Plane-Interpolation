import EPI.SeamMomentsAffine

/-! In the marked residual field the paired sums have mean zero, and the scaled second and third central sums are 3 and 9. -/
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

def paired (x : Point A) (i : Fin 11) := contact x (i.castAdd 11) + contact x (i.natAdd 11)

theorem parameters_eq (s : EPI.Incidence.value Marked.system x = 0) (o : Marked.Open x) :
    parameters x = paired x := by
  funext i
  rw [parameters,paired,quotient,div_eq_iff (o.nonzero _),add_mul,mul_comm
    (contact x (i.natAdd 11)),orbit_eq s]

theorem paired_map (σ : A →+* B) (x : Point A) :
    σ ∘ paired x = paired (σ ∘ x) := by
  funext j
  simp only [paired,contact,Function.comp_apply,map_add]

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

theorem sum_start : ∑ i, paired start i = 0 := by
  rw [← run_sum]
  rfl

theorem moment_two : moment (paired start) 2 = entry 3 0 := by
  simp only [moment,centered,sum_start,sub_zero,Fintype.card_fin]
  rw [← run_sum]
  rfl

theorem moment_three : moment (paired start) 3 = entry 9 0 := by
  simp only [moment,centered,sum_start,sub_zero,Fintype.card_fin]
  rw [← run_sum]
  rfl
end
end EPI.Incidence.Coble.Moments
