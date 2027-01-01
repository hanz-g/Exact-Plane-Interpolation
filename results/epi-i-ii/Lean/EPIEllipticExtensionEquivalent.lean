import EPIEllipticExtensionRankCriterion

/-! The untwisted connecting map, the section count and first cohomology detect the same nonsplit locus. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
variable {A B M N : X.Modules} {F : X.Modules ≌ X.Modules}
open TauCeti.AlgebraicGeometry
variable [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  [GeometricallyConnected (X ↘ Spec (.of K))]


theorem genus_one_tests (h : X.genus K = 1)
    (R : ExtRow (unitLine X) B) [R.E.IsQuasicoherent]
    (l : Module.finrank K (Cohomology B 0) = 1)
    (m : Subsingleton (B ⟶ unitLine X)) :
    let n := ¬ ∃ f : B ⟶ R.E, f ≫ R.p = 𝟙 B
    (n ↔ Subsingleton (Cohomology R.E 1)) ∧
    (n ↔ Function.Bijective (cohomologyδ R.short 0 1 rfl)) ∧
    (n ↔ Module.finrank K Γ(R.E,⊤) = 1) := by
  intro n
  obtain ⟨b,e⟩ := unit_dims h
  have d := nonsplit_of_onto R e
  have u := genus_one_extension h R l m
  exact ⟨⟨fun z => (u z).1,fun s => d (cohomologyδ_surjective R.short 0 1 rfl s)⟩,
    ⟨fun z => (u z).2.1,fun s => d s.2⟩,⟨fun z => (u z).2.2.2,nonsplit_of_one R b l⟩⟩

end
end EPI.ExtRow
