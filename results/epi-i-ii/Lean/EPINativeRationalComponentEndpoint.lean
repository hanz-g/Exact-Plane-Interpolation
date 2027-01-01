import BiranIINativeClosedLineDiagram
import TauCeti.AlgebraicGeometry.Curves.HighDegree
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence

/-! A genuine rational endpoint on a smooth proper genus-zero
component. A nonnegative-degree line has vanishing H¹, and vanishing
also after twisting by the actual endpoint ideal. Consequently the
literal closed unit evaluates its global sections surjectively onto
the same marked endpoint. This is the end-peeling input for a rational
chain; no cohomology or generation assumption for the line is needed. -/
namespace EPI.NativeRationalComponentEndpoint
open CategoryTheory AlgebraicGeometry MonoidalCategory
open Scheme.Modules BiranII.NativeClosedLineDiagram
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_genus_zero_nonnegative_line_endpoint_surjective
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (hgenus : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (s : Spec (.of k) ⟶ X) (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (L : InvertibleSheaf X) (hdeg : 0 ≤ L.eulerDegree k) :
    Subsingleton (Cohomology L.obj 1) ∧
      Subsingleton (Cohomology (L.obj ⊗ s.ker.sheaf) 1) ∧
      Function.Surjective ((nativePushPullLineUnit s.ker.subschemeι L.obj).app ⊤) := by
  let f := X ↘ Spec (.of k)
  let : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  let : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 f :=
    TauCeti.AlgebraicGeometry.relativeDimensionLE_of_smoothOfRelativeDimension 1 f
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 0
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 1
  let : IsClosedImmersion s := s.isClosedImmersion_of_comp_eq_id hs
  let : IsIso (s.ker.subschemeι ≫ f) := s.isIso_ker_subschemeι_comp hs
  let I := s.ker
  have hI : I.IsEffectiveCartier :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      (s := s) (f := f) (hs := hs)).isEffectiveCartier
  let A : InvertibleSheaf X := hI.toInvertibleSheaf
  let N := InvertibleSheaf.tensorProduct L A
  have hA : A.eulerDegree k = -1 :=
    hI.eulerDegree_toInvertibleSheaf_eq_neg_one_of_isIso k I
  have hNdeg : N.eulerDegree k = L.eulerDegree k - 1 := by
    change (InvertibleSheaf.tensorProduct L A).eulerDegree k = L.eulerDegree k - 1
    rw [InvertibleSheaf.eulerDegree_tensorProduct, hA]
    omega
  have hLdeg : 2 * (Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) - 2 <
      L.eulerDegree k := by
    rw [hgenus]
    omega
  have hNgt : 2 * (Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) - 2 <
      N.eulerDegree k := by
    rw [hgenus, hNdeg]
    omega
  have hL : Subsingleton (Cohomology L.obj 1) :=
    InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree L hLdeg
  have hN : Subsingleton (Cohomology N.obj 1) :=
    InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree N hNgt
  let eN : N.obj ≅ L.obj ⊗ I.sheaf := InvertibleSheaf.tensorProductObjIso L A
  have hKernel : Subsingleton (Cohomology (L.obj ⊗ I.sheaf) 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr eN 1).mp hN
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let : IsIso (I.tensorPushforwardSubschemeHom L.obj) :=
    I.isIso_tensorPushforwardSubschemeHom E
  let v : L.obj ⟶ L.obj ⊗ I.pushforwardSubscheme :=
    (ρ_ L.obj).inv ≫ L.obj ◁ I.toPushforwardSubscheme
  let p : L.obj ⊗ I.pushforwardSubscheme ⟶ nativePushPullLine I.subschemeι L.obj :=
    I.tensorPushforwardSubschemeHom L.obj
  have hv : Function.Surjective (v.app ⊤) :=
    I.surjective_tensorRestriction_of_subsingleton_cohomology_one L.obj hKernel
  let : IsIso p := inferInstanceAs (IsIso (I.tensorPushforwardSubschemeHom L.obj))
  have hp : Function.Surjective (p.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (p.app ⊤)).surjective
  have hu : v ≫ p = nativePushPullLineUnit I.subschemeι L.obj := by
    simpa only [v, p, Category.assoc] using I.tensorPushforwardSubschemeHom_unit L.obj
  refine ⟨hL, hKernel, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hp.comp hv y
  have h := congrArg (fun z : L.obj ⟶ nativePushPullLine I.subschemeι L.obj ↦ z.app ⊤ x) hu
  have hu' : (nativePushPullLineUnit I.subschemeι L.obj).app ⊤ x = p.app ⊤ (v.app ⊤ x) := by
    simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using h.symm
  exact ⟨x, hu'.trans hx⟩

end
end EPI.NativeRationalComponentEndpoint
