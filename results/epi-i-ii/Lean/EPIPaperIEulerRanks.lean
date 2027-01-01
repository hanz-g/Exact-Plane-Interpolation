import EPIPaperIEulerTruncate

/-! Translate to and from the closed-fibre statement without any auxiliary choice of basis. -/
namespace EPI.Incidence.Coble.CurveEuler
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}}
open EPI.Incidence.Coble.TwoBranches
open Scheme.Modules

open EPI.Incidence.Coble.PlaneBase (ofRing)
open BiranII.NativeFormalTraitResidueBetti
open BiranII.NativeFlatFiberComparison (betti chi)
open TauCeti.AlgebraicGeometry.Scheme.Modules
variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
variable [Y.Over (Spec (.of K))] {a : ℤ}

def Ranks (M : X.Modules) (q : PrimeSpectrum R) (a : ℤ) : Prop :=
  (∀ i ≥ 2, betti M q i = 0) ∧ chi M q 2 = a

theorem ranks_iff {q : PrimeSpectrum R} {M : X.Modules}
    (r : ∀ i, Module.finrank K (Cohomology (O Y) i) = betti M q i) :
    Value K (O Y) 2 a ↔ (∀ i, Module.Finite K (Cohomology (O Y) i)) ∧ Ranks M q a := by
  have e : eulerCharBelow K Y (O Y) 2 = chi M q 2 := by
    unfold chi
    rw [eulerCharBelow_two,eulerCharBelow_two,r,r]
    rfl
  constructor
  · intro v
    refine ⟨v.finite,fun i hi => ?_,e.symm.trans v.euler⟩
    have := v.vanish i hi
    rw [← r,Module.finrank_zero_of_subsingleton]
  · rintro ⟨h,t,w⟩
    refine ⟨h,fun i hi => ?_,e.trans w⟩
    exact (Module.finrank_eq_zero_iff_of_free K _).mp ((r i).trans (t i hi))

end
end EPI.Incidence.Coble.CurveEuler
