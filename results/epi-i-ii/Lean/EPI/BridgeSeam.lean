import EPI.BridgeMovingPencil

/-! The product of the eleven quotient fibers equals the old degree-twenty-two form exactly, including its scale at infinity. The seam error has zero constant term. -/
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

theorem quotient_at (h : a ≠ 0) : a*a+2 = quotient a * a :=
  (div_mul_cancel₀ _ h).symm

theorem roots (o : Marked.Open x) (l : EPI.Incidence.value Marked.system x = 0) (i : Label) :
    atPair (contact x i) 1 (seam x) = 0 := by
  have h : ∃ j, parameters x j = quotient (contact x i) := by
    rcases halves i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact ⟨_,rfl⟩
    exact ⟨_,change_side l o j⟩
  obtain ⟨j,y⟩ := h
  rw [seam,map_mul,map_prod]
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_univ j)
  rw [map_sub,map_mul,pair_const,axis_value,conic_value,y,one_pow,mul_one,mul_one,
    sq,← quotient_at (o.nonzero _),sub_self]

theorem central (o : Marked.Open x) (l : EPI.Incidence.value Marked.system x = 0) :
    old x 1 0 = seam x := by
  apply sub_eq_zero.mp
  apply (old_sep o).determine (by decide : 22+1 = Fintype.card (Option Label))
    ((old_hom _ _ _).sub (seam_hom x))
  intro i
  rw [map_sub,sub_eq_zero]
  cases i with
  | none =>
    change atPair 1 0 _ = atPair 1 0 _
    have b : atPair 1 0 (Cusp.finite x) = 1 := (endpoints_finite x).2
    simp [old,seam,b,U,axis_value,conic_value]
  | some i => exact (old_vanish o l _ _).trans (roots o l i).symm

def errorFast (x dx : Point K) (a : K) := movingOld (vary x dx) - ruled x a

def variation (x dx : Point K) (a : K) : forms K 2 22 :=
  ⟨(errorFast x dx a).snd,((form_old (vary x dx)).sub (form_ruled x a)).2⟩

theorem error_origin (o : Marked.Open x) (l : EPI.Incidence.value Marked.system x = 0)
    (dx : Point K) (a : K) : (errorFast x dx a).fst = 0 := by
  change origin K (errorFast x dx a) = 0
  rw [errorFast,map_sub,origin_old,origin_ruled,central o l,sub_self]

end
end EPI.Incidence.Coble.Bridge
