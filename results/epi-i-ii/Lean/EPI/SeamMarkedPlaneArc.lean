import EPI.SeamMarkedPlaneDisjoint

/-! Special positions suffice to separate sections over the complete power series ring. -/
namespace EPI.Incidence.Coble.ProjectiveMarks
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPIOneMarkedRees EPI.PolynomialJet EPI.Incidence.Coble.Cusp Image
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.Normal
variable {K : Type u} [Field K] {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K} {q s : H 2 (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y s}
variable {W₀ : Ten → Fin 2 → PowerSeries K}
theorem apart_special {w v : Fin 2 → PowerSeries K}
    (h : PowerSeries.constantCoeff ∘ w ≠ PowerSeries.constantCoeff ∘ v) : Apart w v := by
  obtain ⟨i,t⟩ := Function.ne_iff.mp h
  exact ⟨i,PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [map_sub,isUnit_iff_ne_zero]
    exact sub_ne_zero.mpr (Ne.symm t))⟩

theorem lifted [CharZero K] (m : ReesChange.MarkChanges V W₀) : Separated W₀ := by
  intro j k h
  apply apart_special
  rw [(m.marks j).1,(m.marks k).1]
  intro d
  exact h (sites_injective e (Prod.ext (congrFun d 0) (congrFun d 1)))

theorem disjoint_sections [CharZero K] (m : ReesChange.MarkChanges V W₀) :
    Pairwise (fun j k => Disjoint (Set.range (markedPoint (W₀ j)))
      (Set.range (markedPoint (W₀ k)))) :=
  fun _ _ d => disjoint (lifted m d)

end
end EPI.Incidence.Coble.ProjectiveMarks
