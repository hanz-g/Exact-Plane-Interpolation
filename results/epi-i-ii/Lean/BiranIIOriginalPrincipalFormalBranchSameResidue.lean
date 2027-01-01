import BiranIIOriginalSelectedPrincipalFormalBranch
/-! The actual formal branch goes through the SAME selected residue
arrow after the native parameter-zero cut, not a separately chosen
closed point. Cancellation uses the literal chosen principal inclusion. -/
namespace BiranII.OriginalPrincipalFormalBranchSameResidue
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSelectedPrincipalFormalBranch
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : A →+* k)))
theorem actual_original_principal_formal_branch_same_selected_residue
    (R : CommRingCat.{u}) (β : CommRingCat.of (Polynomial k) ⟶ R)
    (r : R ⟶ CommRingCat.of k) (hEt : Etale (Spec.map β))
    (hr : β ≫ r = CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))
    (δ : R) (hδ : r.hom δ ≠ 0) :
    let E : (Spec R).Opens := PrimeSpectrum.basicOpen δ
    ∀ (K : CommRingCat.{u}) (sZero : Spec K ⟶ E.toScheme) (α : K ⟶ CommRingCat.of k),
    Spec.map α ≫ sZero ≫ E.ι = Spec.map r →
    ∃ (g : R →+* A) (l : Spec (CommRingCat.of A) ⟶ E.toScheme),
      l ≫ E.ι = Spec.map (CommRingCat.ofHom g) ∧
      g.comp β.hom = Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X ∧
      PowerSeries.constantCoeff.comp g = r.hom ∧
      c ≫ l = Spec.map α ≫ sZero ∧
      (l ≫ E.ι) ≫ Spec.map β =
        Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X)) := by
  intro E K sZero α hResidue
  obtain ⟨g,l,hl,hg,hgr,hPoint,hParameter⟩ :=
    actual_original_selected_principal_formal_branch k R β r hEt hr δ hδ
  refine ⟨g,l,hl,hg,hgr,?_,hParameter⟩
  apply (cancel_mono E.ι).mp
  calc
    _ = c ≫ l ≫ E.ι := Category.assoc _ _ _
    _ = Spec.map r := hPoint
    _ = Spec.map α ≫ sZero ≫ E.ι := hResidue.symm
    _ = _ := (Category.assoc _ _ _).symm
end
end BiranII.OriginalPrincipalFormalBranchSameResidue
