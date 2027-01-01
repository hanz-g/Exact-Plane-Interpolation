import TauCeti.RingTheory.RegularLocalRing.OfQuotient
import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
import EPIPaperIThicknessRegularFactors

/-! Lift regularity from either one of the two regular branches, without a Jacobian matrix. -/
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

variable {K : Type u} [Field K]

theorem regular_line (u : LinearStalk K R) : IsRegularLocalRing R := by
  obtain ⟨y,⟨v⟩⟩ := u
  obtain ⟨x,_,⟨e⟩⟩ := affine_chart y
  exact IsRegularLocalRing.of_ringEquiv (v.trans e).symm

theorem lift [IsLocalRing R] [IsNoetherianRing R] {x : R}
    (h : A ≠ ⊤) (e : A = Ideal.span {x}) (n : x ∈ R⁰)
    (u : LinearStalk K (R ⧸ A)) : IsRegularLocalRing R := by
  subst A
  have := regular_line u
  exact TauCeti.IsRegularLocalRing.of_quotient_nonZeroDivisor R
    (le_maximalIdeal h (Ideal.subset_span (Set.mem_singleton x))) n

theorem lift_union [IsLocalRing R] [IsNoetherianRing R] {x y : R}
    (q : ProductAt A B t x y) (s : t ∈ maximalIdeal R)
    (a : A ≠ ⊤ → LinearStalk K (R ⧸ A))
    (b : B ≠ ⊤ → LinearStalk K (R ⧸ B)) : IsRegularLocalRing R := by
  by_cases u : A = ⊤
  · have v : B ≠ ⊤ := by
      intro w
      have i : IsUnit x := Ideal.span_singleton_eq_top.mp (q.left.symm.trans u)
      have j : IsUnit y := Ideal.span_singleton_eq_top.mp (q.right.symm.trans w)
      rw [← q.equation] at s
      exact notMem_maximalIdeal.mpr (i.mul j) s
    exact lift v q.right q.second (b v)
  exact lift u q.left q.first (a u)

end
end EPI.Incidence.Coble.Thickness
