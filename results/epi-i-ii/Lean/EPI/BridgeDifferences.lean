import EPI.BridgeMatch

/-! The normalized difference map is onto. Its kernel is exactly the twelve-dimensional image of the pencil. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q P : Bin K} {F G : Bin (Bin K)}
variable {x : Point K} {e : FieldOfDefinition →+* K} {a b : K}

variable {l : EPI.Incidence.value Marked.system x = 0} {o : Marked.Open x}

open Module

def differences (x : Point K) : forms K 2 22 →ₗ[K] (Fin 11 → K) where
  toFun p i := normalized x p.val (i.castAdd 11) - normalized x p.val (i.natAdd 11)
  map_add' p q := by funext i;simp [normalized,add_div];ring
  map_smul' a p := by funext i;simp [normalized,smul_eq_C_mul];ring

theorem difference_zero (x : Point K) (p : forms K 2 22) :
    differences x p = 0 ↔ paired x p.val := by
  rw [funext_iff]
  simp [differences,paired,sub_eq_zero]

theorem diff_surjective (o : Marked.Open x) : Function.Surjective (differences x) := by
  intro y
  let z : Label → K := Fin.append y (fun _ : Fin 11 => (0:K))
  let f : Option Label → K
    | none => 0
    | some i => z i * contact x i ^ 11
  obtain ⟨p,d⟩ := (old_sep o).onto (by decide : Fintype.card (Option Label) ≤ 22+1) f
  have r (i : Label) : normalized x p.val i = z i := by
    have l : atPair (contact x i) 1 p.val = z i * contact x i ^ 11 := congrFun d (some i)
    rw [normalized,l,mul_div_cancel_right₀ _ (pow_ne_zero _ (o.nonzero i))]
  refine ⟨p,?_⟩
  funext i
  change normalized x p.val _ - normalized x p.val _ = _
  rw [r,r]
  unfold z
  rw [Fin.append_left,Fin.append_right,sub_zero]

theorem diff_kernel (o : Marked.Open x) :
    finrank K (LinearMap.ker (differences x)) = 12 := by
  let := EPI.Leading.forms_finite K 22
  have r := (differences x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (diff_surjective o),finrank_top,finrank_pi,
      Fintype.card_fin,EPI.Leading.forms_rank] at r
  omega

end
end EPI.Incidence.Coble.Bridge
