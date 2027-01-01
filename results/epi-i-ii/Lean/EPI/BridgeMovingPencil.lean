import EPI.BridgeMovingOld

/-! The perturbed quadratic pencil, and the eleven original fibers on the ruled arm with their common leading coefficient. -/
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

variable {i j : Fin 11} {c y : K}

def movingAxis (a : K) := jet (axis K) (C a * back K)
def fiber (a c : K) := fixed (conic K) - fixed (C c) * movingAxis a
def ruled (x : Point K) (a : K) :=
  fixed (C (x 4)) * ∏ i : Fin 11, fiber a (parameters x i)
def seam (x : Point K) :=
  C (x 4) * ∏ i : Fin 11, (conic K - C (parameters x i) * axis K)

theorem form_axis (a : K) : form 2 (movingAxis a) :=
  ⟨axis_form K,(back_hom K).C_mul _⟩

theorem form_fiber (a c : K) : form 2 (fiber a c) :=
  (form_fixed (conic_form K)).sub ((form_fixed (isHomogeneous_C _ _)).mul (form_axis a))

theorem form_ruled (x : Point K) (a : K) : form 22 (ruled x a) := by
  have d : form 22 (∏ i, fiber a (parameters x i)) := by
    simpa using form.prod univ (fun i => fiber a (parameters x i)) fun _ _ => form_fiber a _
  exact (form_fixed (isHomogeneous_C _ _)).mul d

@[simp] theorem origin_axis (a : K) : origin K (movingAxis a) = axis K := rfl

theorem origin_ruled (x : Point K) (a : K) : origin K (ruled x a) = seam x := by
  simp [ruled,seam,fiber]

theorem seam_hom (x : Point K) : (seam x).IsHomogeneous 22 :=
  origin_ruled x 0 ▸ (show (origin K (ruled x 0)).IsHomogeneous 22 from (form_ruled x 0).1)

theorem eval_axis (u : D K) (a : K) : deval u (movingAxis a) = u + eps a := by
  rw [movingAxis,eval_jet]
  simp [axis,back]

def scalar (c : K) : D K := jet c 0
def valFiber (a c : K) (u : D K) := u*u+2 - scalar c*(u+eps a)

theorem eval_fiber (u : D K) (a c : K) :
    deval u (fiber a c) = valFiber a c u := by
  rw [fiber,map_sub,map_mul,eval_axis,eval_fixed,eval_fixed,aeval_C]
  change _ - scalar c * _ = _
  simp [conic,quadratic,valFiber,sq,map_ofNat]

end
end EPI.Incidence.Coble.Bridge
