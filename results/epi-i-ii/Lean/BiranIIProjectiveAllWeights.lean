import BiranIIProjectiveWeightedCohomology

/-! A single finiteness conclusion uniform in the test ring, the
horizontal and vertical ideals, and the cohomological degree. -/
namespace BiranII.ExplicitProjectivity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry
noncomputable section
universe u
set_option autoImplicit false
variable {Y Z X B : Scheme.{u}}

theorem Projective.unassoc {R : Type u} [CommRing R] {f : X ⟶ Z} {j : Z ⟶ B}
    {r : B ⟶ Spec (.of R)} (h : Projective (f ≫ j ≫ r)) : Projective ((f ≫ j) ≫ r) := by
  rw [Category.assoc]
  exact h

theorem Projective.separated {R : Type u} [CommRing R] {π : X ⟶ Spec (.of R)}
    (h : Projective π) : IsSeparated π := by
  let _ : X.Over (Spec (.of R)) := ⟨π⟩
  have _ : X.IsProjectiveOver R := h
  exact inferInstanceAs (IsSeparated (X ↘ Spec (.of R)))

def AllWeights (p : X ⟶ B) (g : X ⟶ Z) (a : Z ⟶ Y) : Prop :=
  ∀ {S : Type u} [CommRing S] [IsNoetherianRing S] (l : Spec (.of S) ⟶ B)
    (D : Y.Modules), HasNativeCofinalFrames D →
    ∀ (I : X.IdealSheafData) (J : Z.IdealSheafData),
    let _ : (pullback p l).Over (Spec (.of S)) := ⟨pullback.snd p l⟩
    let L := siteTensor ((Scheme.Modules.pullback (g ≫ a)).obj D)
      (siteTensor I.sheaf ((Scheme.Modules.pullback g).obj J.sheaf))
    ∀ q : ℕ, Module.Finite S (Cohomology ((Scheme.Modules.pullback (pullback.fst p l)).obj L) q)

theorem Projective.allWeights {R : Type u} [CommRing R] {p : X ⟶ B}
    {e : B ≅ Spec (.of R)} (h : Projective (p ≫ e.hom))
    [IsLocallyNoetherian B] [IsLocallyNoetherian Z] (g : X ⟶ Z) (a : Z ⟶ Y) :
    AllWeights p g a := by
  intro S _ _ l D fr I J
  obtain ⟨fp,qc⟩ := actual_native_cofinal_line_finitePresentation_and_quasicoherent D fr
  exact h.weighted l (g ≫ a) g D I J

end
end BiranII.ExplicitProjectivity
