import EPIPaperICommonNestedMinimalComplex094
import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import EPIPaperICommonNormalDirectionsAmbient093

/-! I 2.6. Proper flat families supply one minimal complex for every base change. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct
universe u
variable {R : Type u} [CommRing R] {Y X : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Minimal finite free complexes valid after all base changes. -/
variable [Y.Over (Spec (.of R))] (M : Y.Modules)
  (Q : CochainComplex (ModuleCat.{u} R) ℤ)

/-- A complex computing all cohomology groups of all base changes. -/
def Represents : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S] (Z : Scheme.{u}) [Z.Over (Spec (.of S))]
    (g : Z ⟶ Y), IsPullback g (Z ↘ Spec (.of S)) (Y ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) → ∀ n : ℕ,
    Nonempty ((extended Q S).homology n ≃ₗ[S] Cohomology ((Scheme.Modules.pullback g).obj M) n)

/-- One minimal complex before specialization. This construction
does not require any dimension bound on the total space or its fibres. -/
theorem minimal_model [IsLocalRing R] [IsNoetherianRing R]
    [CompactSpace Y] [IsAffineHom (pullback.diagonal (terminal.from Y))] [M.IsQuasicoherent]
    (hM : ∀ y : Y, Module.Flat R (M.presheaf.stalk y))
    (hfin : ∀ n, Module.Finite R (Cohomology M n)) :
    ∃ Q : CochainComplex (ModuleCat.{u} R) ℤ, Q.IsStrictlyGE 0 ∧ Q.IsMinimal ∧
      (∀ i, Module.Free R (Q.X i) ∧ Module.Finite R (Q.X i)) ∧ Represents M Q := by
  obtain ⟨ι, _, _, U, hU, hcover⟩ := Y.exists_finite_linearOrder_cover_isAffineOpen_inf
  obtain ⟨P, _, hP₀, hP₁, f, _, _, e⟩ :=
    exists_finite_projective_complex_cohomology_pullback U M hU hcover hM hfin
  obtain ⟨T,u,t,l,c⟩ := minimize P ((Nat.card ι : ℤ) - 1) f
  refine ⟨T,u,t,l,?_⟩
  intro S _ _ Z _ g b n
  exact ⟨(c S n).some ≪≫ₗ (e S Z g b n).some⟩
end

section
/-! Paper I, Proposition 2.6. A canonical source of good section tests for a proper flat family. -/
variable [IsLocalRing R] [IsNoetherianRing R] [Y.Over (Spec (.of R))]
  [IsProper (Y ↘ Spec (.of R))] [Flat (Y ↘ Spec (.of R))]

/-- All hypotheses on the complex follow from properness and flatness
of the total family and invertibility of the one sheaf on it. -/
theorem proper_model (N : InvertibleSheaf Y) :
    ∃ Q : CochainComplex (ModuleCat.{u} R) ℤ, Q.IsStrictlyGE 0 ∧ Q.IsMinimal ∧
      (∀ i, Module.Free R (Q.X i) ∧ Module.Finite R (Q.X i)) ∧
      Represents (R := R) N.obj Q := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of R))
  have : IsSeparated (terminal.from Y) := by
    rw [← terminal.comp_from (Y ↘ Spec (.of R))]
    infer_instance
  exact minimal_model N.obj (fun y => N.obj.flat_stalk_over_base R y)
    (fun n => finite_cohomology_of_isProper R N.obj n)
end

section
/-! Paper I, Proposition 2.6. Sections and obstructions of the first differential. -/
variable [Y.Over (Spec (.of R))] {M : Y.Modules}
  {Q : CochainComplex (ModuleCat.{u} R) ℤ} (h : Represents M Q)

/-- A morphism of free modules on the base, independent of the test algebra. -/
abbrev firstTest (Q : CochainComplex (ModuleCat.{u} R) ℤ) := (Q.d 0 1).hom

/-- Sections over any base change, including non-reduced test algebras. -/
def Represents.sections [Q.IsStrictlyGE 0]
    (S : Type u) [CommRing S] [Algebra R S] [X.Over (Spec (.of S))] (g : X ⟶ Y)
    (b : IsPullback g (X ↘ Spec (.of S)) (Y ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    LinearMap.ker ((firstTest Q).baseChange S) ≃ₗ[S]
      Γ((Scheme.Modules.pullback g).obj M,⊤) :=
  (zeroComplexKernel Q S).symm ≪≫ₗ (h S X g b 0).some ≪≫ₗ
    cohomologyZeroBaseLinearEquiv S X _

/-- The obstruction space of the special map is exactly H¹ on the central fibre. -/
def Represents.obstruction [IsLocalRing R] [X.Over (Spec (.of (ResidueField R)))]
    (m : Q.IsMinimal) (g : X ⟶ Y)
    (b : IsPullback g (X ↘ Spec (.of (ResidueField R))) (Y ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))))) :
    ((ResidueField R ⊗[R] Q.X 1) ⧸
      LinearMap.range ((firstTest Q).baseChange (ResidueField R))) ≃ₗ[ResidueField R]
      Cohomology ((Scheme.Modules.pullback g).obj M) 1 :=
  (minimalCokernel Q m).symm ≪≫ₗ (h (ResidueField R) X g b 1).some
end

end
end EPI.Incidence.NormalDirections.Nested
