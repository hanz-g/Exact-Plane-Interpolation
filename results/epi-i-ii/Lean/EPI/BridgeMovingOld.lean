import EPI.BridgeMovingLine

/-! The old member defined by its line and exceptional factors vanishes at all twenty-two perturbed contacts, over the dual numbers. -/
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

variable {u v : D K} {dx : Point K} {f g : D (Bin K)}

variable {t : Point (D K)}

def branchFactor (c : D K) := fixed (X 0) - dc c * fixed (X 1)
def movingFinite (t : Point (D K)) := ∏ j : Pairs, branchFactor (contact t (Image.label j))
def movingOld (t : Point (D K)) := movingU t * movingFinite t

theorem form_old (t : Point (D K)) : form 22 (movingOld t) := by
  have l (c : D K) : form 1 (branchFactor c) := by
    refine (form_fixed (isHomogeneous_X _ _)).sub ?_
    exact (form_dc _).mul (form_fixed (isHomogeneous_X _ _))
  have d : form 18 (movingFinite t) := by
    simpa [Pairs,movingFinite] using form.prod (n:=1) univ
      (fun j : Pairs => branchFactor (contact t (Image.label j))) fun _ _ => l _
  exact (form_u t).mul d

theorem origin_old (x dx : Point K) : origin K (movingOld (vary x dx)) = old x 1 0 := by
  rw [movingOld,map_mul,origin_u,movingFinite,map_prod,old,← product_linear]
  simp only [map_one,map_zero,one_mul,zero_mul,add_zero]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [branchFactor,map_sub,map_mul,origin_fixed,origin_dc,origin_fixed]
  change (X 0 : Bin K) - C (contact x (Image.label j)) * X 1 =
    C (1:K) * X 0 - C (contact x (Image.label j)) * X 1
  rw [map_one,one_mul]

theorem moving_zero (o : Marked.Open x) (l : Unpaired (vary x dx)) (i : Label) :
    deval (contact (vary x dx) i) (movingOld (vary x dx)) = 0 := by
  rw [movingOld,map_mul]
  rcases all_labels i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [u_zero o l,zero_mul]
  rw [movingFinite,map_prod]
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_univ j)
  simp [branchFactor]

end
end EPI.Incidence.Coble.Bridge
