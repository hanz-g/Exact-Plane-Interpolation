import EPI.VaryArrow

/-! Prescribing the two endpoint values is equivalent to prescribing a linear form. Nondegeneracy of the central Hessian realizes every such form by a velocity. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}


variable {F : H 3 K} {F' : H 3 L}

variable {u : FamilyMarks x} {v : Ten → K × K}

open EPI.Leading
variable {U : Fin 2 → K} {U' : Fin 2 → L}


def interpolate (x : Point K) (a : Fin 2 → K) : R K :=
  C (a 1 / x 4) * X 0 + C (a 0 / (2*x 0^5) - 16*(a 1 / x 4)) * X 1

theorem interpolates [CharZero K] (o : Marked.Open x) (a : Fin 2 → K) :
    (interpolate x a).IsHomogeneous 1 ∧ 2*x 0^5*atStart (interpolate x a) = a 0 ∧
      atEnd x (interpolate x a) = a 1 := by
  have h : x 0 ≠ 0 := o.base
  have y : x 4 ≠ 0 := o.top
  refine ⟨((isHomogeneous_X K (0:Fin 2)).C_mul _).add
    ((isHomogeneous_X K (1:Fin 2)).C_mul _),?_,?_⟩
  · simp [interpolate,atStart]
    field_simp
    ring
  simp [interpolate,atEnd,div_mul_cancel₀ _ y]

theorem endpoint_onto [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (z : Equation (point e) F) :
    Function.Surjective (endpointsMap (point e) (affine F)) := by
  intro c
  obtain ⟨a,h,k⟩ := interpolates (opens e) c
  have b := (affine_sextic e z).1.order 0
  have t := split_polar e z 0
  rw [first_site] at b t
  obtain ⟨U,d⟩ := realizes t b.1 (homogeneous_at_zero a)
  have l := lower_zero d (by decide : 1 < 2)
  rw [unshift,map_sub,sub_eq_zero,homogeneousComponent_eq_self a] at l
  refine ⟨U,?_⟩
  change ![2*(point e 0)^5*atStart (top 1 (directional (affine F) U)),
    atEnd (point e) (top 1 (directional (affine F) U))] = c
  rw [← l,h,k]
  funext i
  fin_cases i <;> rfl

theorem matrix_unit [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (z : Equation (point e) F) :
    IsUnit (LinearMap.toMatrix' (endpointsMap (point e) (affine F))) := by
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  intro b
  obtain ⟨u,l⟩ := endpoint_onto e z b
  exact ⟨u,by rw [LinearMap.toMatrix'_mulVec,l]⟩

end
end EPI.Incidence.Coble.Deform
