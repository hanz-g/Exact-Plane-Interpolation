import EPI.SeamDivision

/-! Normalize the first derivative of the sextic at the two tangent branches. This fixes the scalar in the transverse parameter. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

structure Aligned (x : Point K) (f : R K) : Prop where
  order : f ∈ markedIdeal (0,0) ^ 1
  degree : f.totalDegree ≤ 6
  start : 2 * x 0 ^ 5 * atStart (top 1 f) = -(pairs x ^ 2)
  finish : atEnd x (top 1 f) = -1

theorem Aligned.balanced (t : Aligned (point e) f) :
    Balanced (point e) (top 1 f) := by
  refine ⟨?_,by rw [t.start,t.finish,mul_neg_one]⟩
  intro l
  have h := t.start
  rw [l,mul_zero,eq_neg_iff_add_eq_zero,zero_add] at h
  exact pow_ne_zero 2 (pairs_ne e) h

def target (x : Point K) : R K :=
  C (-(2 * x 0 ^ 5 * x 4)⁻¹) * Normal.tangent x

theorem target_hom (x : Point K) : (target x).IsHomogeneous 1 :=
  (Normal.tangent_linear x).C_mul _

theorem target_aligned [CharZero K] (o : Marked.Open x) : Aligned x (target x) := by
  have h : x 0 ≠ 0 := o.base
  have v : x 4 ≠ 0 := o.top
  have p : top 1 (target x) = target x := homogeneousComponent_eq_self (target_hom x)
  refine ⟨homogeneous_at_zero (target_hom x),(target_hom x).totalDegree_le.trans (by decide),?_,?_⟩
  · rw [p]
    simp [target,Normal.tangent,atStart,coord,smul_eq_C_mul]
    field_simp
    ring
  rw [p]
  simp [target,Normal.tangent,atEnd,coord,smul_eq_C_mul]
  field_simp

theorem direction_bound (U : Fin 2 → K) (h : F.IsHomogeneous 6) :
    (direction U (affine F)).totalDegree ≤ 6 := by
  rw [Normal.affine_direction]
  have t : (direction (Normal.up K U) F).IsHomogeneous 5 :=
    IsHomogeneous.sum _ _ _ (fun i _ => h.pderiv.C_mul _)
  exact (affine_degree t).trans (by decide)

theorem align [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (z : Equation (point e) F) : ∃ U, Aligned (point e) (direction U (affine F)) := by
  have b := target_aligned (opens e)
  have a := (affine_sextic e z).1.order 0
  have t := Normal.split_polar e z 0
  rw [first_site] at a t
  obtain ⟨U,h⟩ := Normal.realizes t a.1 b.order
  have l := Normal.lower_zero h (by decide : 1 < 2)
  change top 1 (shift (0,0) (target _ - direction U (affine F))) = 0 at l
  rw [unshift,map_sub,sub_eq_zero] at l
  exact ⟨U,Normal.velocity_one U a.1,direction_bound U z.degree,by rw [← l,b.start],by rw [← l,b.finish]⟩

end
end EPI.Incidence.Coble.Seam
