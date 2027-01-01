import EPIPaperIThicknessProduct

/-! A simple product has two regular local generators, chosen so that their product is exactly the given parameter. -/
namespace EPI.Incidence.Coble.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
open EPI.Incidence.Coble.TwoBranches
open IsLocalRing
variable {R S : Type u} [CommRing R] [CommRing S]
variable {A B : Ideal R} {t : R}
open scoped nonZeroDivisors

structure ProductAt (A B : Ideal R) (t : R) (a b : R) : Prop where
  left : A = Ideal.span {a}
  right : B = Ideal.span {b}
  first : a ∈ R⁰
  second : b ∈ R⁰
  equation : a*b = t

theorem exact_product [IsLocalRing R] (e : A * B = Ideal.span {t}) (ht : t ∈ R⁰) :
    ∃ a b, ProductAt A B t a b := by
  obtain ⟨a,ha,b,hb,rfl⟩ := factor e ht
  obtain ⟨x,y⟩ := mul_mem_nonZeroDivisors.mp ht
  refine ⟨a,b,generated ha hb y e,generated hb ha x ?_,x,y,rfl⟩
  rw [mul_comm B,mul_comm b,e]

theorem ProductAt.pair {a b : R} (h : ProductAt A B t a b) :
    A ⊔ B = Ideal.span {a,b} := by
  rw [h.left,h.right,← Ideal.span_union,Set.singleton_union]

end
end EPI.Incidence.Coble.Thickness
