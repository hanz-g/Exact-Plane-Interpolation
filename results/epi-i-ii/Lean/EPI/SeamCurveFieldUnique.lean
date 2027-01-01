import EPI.SeamCurveFieldIso

/-! A nonempty chart determines the isomorphism of smooth proper integral curves uniquely. -/
namespace EPI.Incidence.Coble.CurveField
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
variable {K : Type u} [Field K] {X Y S : Scheme.{u}}
theorem unique [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ SpecOf K) (q : Y ⟶ SpecOf K) [IsProper p] [IsProper q]
    [SmoothOfRelativeDimension 1 p] [SmoothOfRelativeDimension 1 q]
    (i : S ⟶ X) (j : S ⟶ Y) [Nonempty S] [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ p = j ≫ q) :
    ∃! e : X ≅ Y, e.hom ≫ q = p ∧ i ≫ e.hom = j := by
  obtain ⟨e,b,c⟩ := extend p q i j h
  refine ⟨e,⟨b,c⟩,fun g r => ?_⟩
  apply Iso.ext
  exact ext_of_isDominant_of_isSeparated q (r.1.trans b.symm) i (r.2.trans c.symm)

end
end EPI.Incidence.Coble.CurveField
