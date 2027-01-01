import EPI.BridgeVariation

/-! The differential of the marked matching equations. Each fast row is a quotient velocity times its nonzero row weight. The slow row is minus the variation of the denominator. -/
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

variable {z : Fin 11 → K}

theorem difference_formula (o : Marked.Open x) (l : EPI.Incidence.value Marked.system x = 0)
    (p : Pencil x dx a z) (i : Fin 11) :
    differences x (variation x dx a) i = weight x i * z i := by
  change normalized x _ _ - normalized x _ _ = _
  rw [contact_value o l p.1 a _ (show parameters x i = quotient (firstEnd x i) from rfl),
    contact_value o l p.1 a _ (change_side l o i),← mul_sub]
  exact congrArg _ (speed_diff (p.2 i) (o.nonzero _) (o.nonzero _) rfl (change_side l o i))

def slowVariation (a : K) : forms K 2 2 :=
  ⟨(fixed (axis K) - movingAxis a).snd,
    ((form_fixed (axis_form K)).sub (form_axis a)).2⟩

theorem slow_formula (a : K) : endpoint K (slowVariation a) = -a := by
  simp [slowVariation,endpoint,movingAxis,fixed,back]

def unscaled (x dx : Point K) (a : K) : (Fin 11 → K) × K :=
  (differences x (variation x dx a),endpoint K (slowVariation a))

theorem all_rows (e : FieldOfDefinition →+* K) (z : Fin 11 → K) (c : K) :
    ∃ dx a, Unpaired (vary (point e) dx) ∧ unscaled (point e) dx a = (z,c) := by
  let o := opens e
  let l := point_solves e
  obtain ⟨dx,b,_⟩ := eleven o l (point_unit e) (-c) (fun i => z i / weight (point e) i)
  refine ⟨dx,-c,b.1,Prod.ext (funext fun i => ?_) ((slow_formula (-c)).trans (neg_neg _))⟩
  exact (difference_formula o l b i).trans (mul_div_cancel₀ _ (weight_ne o l i))

theorem joint (e : FieldOfDefinition →+* K) (y : Fast (point e)) (c : K) :
    ∃ dx a, Unpaired (vary (point e) dx) ∧
      boundary (point e) (variation (point e) dx a,slowVariation a) = (y,c) := by
  obtain ⟨z,rfl⟩ := (motionSpace (point e)).mkQ_surjective y
  obtain ⟨dx,a,h,t⟩ := all_rows e z c
  exact ⟨dx,a,h,congrArg (fun p => ((motionSpace (point e)).mkQ p.1,p.2)) t⟩

end
end EPI.Incidence.Coble.Bridge
