import EPIRegularCentreGlobal

/-! Pullback along a blowup with local regular pairs preserves all cohomology
of any finite locally free sheaf, including the structure sheaf. -/
namespace EPI.Incidence.Coble.CentreCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingTheory.Sequence reesAlgebra
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} {I : X.IdealSheafData}

variable [IsLocallyNoetherian X]

def comparison (R : Type u) [CommRing R] [X.Over (Spec (CommRingCat.of R))]
    [I.blowup.Over (Spec (CommRingCat.of R))] [I.blowupToBase.IsOver (Spec (CommRingCat.of R))]
    (p : Pairs I) (E : FiniteLocallyFreeSheaf X) (n : ℕ) :
    Cohomology E.obj n ≃ₗ[R]
      Cohomology ((FiniteLocallyFreeSheaf.pullback I.blowupToBase).obj E).obj n :=
  I.blowupToBase.cohomologyPullbackLinearEquivOfIsIsoApp R (functions p) (higher p) E n

theorem pull_vanish {R : Type u} [CommRing R] (π : X ⟶ Spec (CommRingCat.of R))
    (p : Pairs I) (E : FiniteLocallyFreeSheaf X) (n : ℕ)
    (t : Subsingleton (Cohomology E.obj n)) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback I.blowupToBase).obj E.obj) n) := by
  let _ : X.Over (Spec (CommRingCat.of R)) := ⟨π⟩
  let _ : I.blowup.Over (Spec (CommRingCat.of R)) := ⟨I.blowupToBase ≫ π⟩
  have : I.blowupToBase.IsOver (Spec (CommRingCat.of R)) := ⟨rfl⟩
  exact (comparison R p E n).surjective.subsingleton

end
end EPI.Incidence.Coble.CentreCohomology
