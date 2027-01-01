import BiranIIEtaleFormalParameterLift
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.PowerSeries.Inverse

/-! The already chosen original principal base E has an actual
formal branch through the same rational residue, carrying the
actual polynomial parameter to X, not an independent lift
or a different selected open. -/
namespace BiranII.OriginalSelectedPrincipalFormalBranch
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.EtaleFormalParameterLift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)

theorem actual_original_selected_principal_formal_branch
    (R : CommRingCat.{u}) (β : CommRingCat.of (Polynomial k) ⟶ R)
    (r : R ⟶ CommRingCat.of k) (hEt : Etale (Spec.map β))
    (hr : β ≫ r = CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))
    (δ : R) (hδ : r.hom δ ≠ 0) :
    let E : (Spec R).Opens := PrimeSpectrum.basicOpen δ
    ∃ (g : R →+* A) (l : Spec (CommRingCat.of A) ⟶ E.toScheme),
      l ≫ E.ι = Spec.map (CommRingCat.ofHom g) ∧
      g.comp β.hom = Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X ∧
      PowerSeries.constantCoeff.comp g = r.hom ∧
      Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : A →+* k)) ≫ l ≫ E.ι = Spec.map r ∧
      (l ≫ E.ι) ≫ Spec.map β =
        Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X)) := by
  have hEt' : β.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp hEt
  have hr' : r.hom.comp β.hom = Polynomial.evalRingHom (0 : k) :=
    congrArg CommRingCat.Hom.hom hr
  obtain ⟨g,hg,hgr⟩ := actual_etale_formal_parameter_lift β.hom r.hom hEt' hr'
  let E : (Spec R).Opens := PrimeSpectrum.basicOpen δ
  have hu : IsUnit (g δ) := PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr ((RingHom.congr_fun hgr δ).symm ▸ hδ))
  let f := Spec.map (CommRingCat.ofHom g)
  have hRange : Set.range f ⊆ Set.range E.ι := by
    rintro _ ⟨x,rfl⟩
    apply Scheme.Hom.mem_opensRange.mp
    rw [E.opensRange_ι]
    change g δ ∉ x.asIdeal
    intro hx
    exact x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem hx hu)
  let l := IsOpenImmersion.lift E.ι f hRange
  have hl : l ≫ E.ι = f := IsOpenImmersion.lift_fac E.ι f hRange
  refine ⟨g,l,hl,hg,hgr,?_,?_⟩
  · rw [hl,← Spec.map_comp]
    congr 1
    exact ConcreteCategory.hom_ext _ _ (RingHom.congr_fun hgr)
  · rw [hl,← Spec.map_comp]
    congr 1
    exact ConcreteCategory.hom_ext _ _ (RingHom.congr_fun hg)
end
end BiranII.OriginalSelectedPrincipalFormalBranch
