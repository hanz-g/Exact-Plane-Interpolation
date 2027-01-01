import EPIPaperICommonFastModelPaired

/-! I, §7.1. The map of the main line to the central curve is finite, surjective, and integral on its target. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open Scheme.Modules CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open EPI.NativeBinaryClosedUnionHOne
variable {X Y Z C S : Scheme.{u}} {I J : X.IdealSheafData}
open TauCeti (tensorPow)
open CategoryTheory.Functor MonoidalCategory
variable (j : Y ⟶ X) {M N : X.Modules} {L : InvertibleSheaf X}

section
/-! I, §7.1. Both pairs lie away from the horizontal mark. -/
variable {R : Scheme.{u}} {f : X ⟶ Z} {π : X ⟶ S} {ρ : R ⟶ S}
namespace Paired
variable (d : Paired f π ρ)

theorem different {i j : Fin 4} (e : i ≠ j) (x y : S) : d.ends i x ≠ d.ends j y := by
  intro h
  have p : d.ends i x ∈ ((d.ends i).ker ⊔ (d.ends j).ker).support := by
    rw [support_sup]
    exact ⟨(d.ends i).range_subset_ker_support ⟨_,rfl⟩,(d.ends j).range_subset_ker_support ⟨_,h.symm⟩⟩
  rw [d.separate e,support_top] at p
  exact p

theorem ends_in [Subsingleton S] {s : S ⟶ R} [IsClosedImmersion s]
    {V : Z.Opens} (e : d.ν ⁻¹ᵁ V = s.ker.support.compl) (i : Fin 4) (x : S) :
    d.ν (d.ends i x) ∈ V := by
  have a : ∀ y, d.ν y ∉ V → y = s x := by
    intro y h
    have b : y ∈ (s.ker.support : Set R) := by
      by_contra w
      exact h (e.ge w)
    rw [s.support_ker,s.isClosedEmbedding.isClosed_range.closure_eq] at b
    obtain ⟨z,rfl⟩ := b
    rw [Subsingleton.elim z x]
  have b : ∃ j, i ≠ j ∧ d.ends i ≫ d.ν = d.ends j ≫ d.ν := by
    fin_cases i
    · exact ⟨1,by decide,d.first.pair⟩
    · exact ⟨0,by decide,d.first.pair.symm⟩
    · exact ⟨3,by decide,d.last.pair⟩
    exact ⟨2,by decide,d.last.pair.symm⟩
  obtain ⟨j,u,v⟩ := b
  by_contra h
  refine d.different u x x ((a _ h).trans (a _ ?_).symm)
  rwa [← Scheme.Hom.comp_apply,← v,Scheme.Hom.comp_apply]

theorem two_points [Subsingleton S] {s : S ⟶ R} [IsClosedImmersion s]
    {V : Z.Opens} (e : d.ν ⁻¹ᵁ V = s.ker.support.compl) (x : S) : Nontrivial Z := by
  refine ⟨_,_,show d.ν (d.ends 0 x) ≠ d.ν (s x) from fun h => ?_⟩
  have a := d.ends_in e 0 x
  rw [h] at a
  exact e.le a (s.range_subset_ker_support ⟨_,rfl⟩)

end Paired
end

section
/-! I, §7.1. The main component is finite and schematically dominant, so the contracted fibre is integral. -/
variable {R : Scheme.{u}} {f : X ⟶ Z} {π : X ⟶ S} {ρ : R ⟶ S}
namespace Paired
variable (d : Paired f π ρ)

theorem finite [IsContraction f] [Nontrivial Z] [IsIntegral R]
    [TopologicalSpace.NoetherianSpace R] (h : topologicalKrullDim R ≤ 1) :
    IsFinite d.ν ∧ AlgebraicGeometry.IsIntegral Z ∧ Function.Surjective d.ν := by
  have := d.closed
  have : IsProper d.ν := by unfold ν;infer_instance
  have := d.dominant
  have := d.ν.isFinite_of_isDominant h
  have s : Function.Surjective d.ν := d.ν.surjective
  exact ⟨inferInstance,(isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨s.irreducibleSpace d.ν.continuous,IsSchemeTheoreticallyDominant.isReduced d.ν⟩,s⟩

end Paired
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
