import TauCeti.AlgebraicGeometry.Curves.HighDegree
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.Cohomology.Genus
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-! Native genus-two degree-nine line restriction to a degree-three effective Cartier divisor. -/
namespace EPI.Incidence.Coble.SectionCurve
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Scheme.IdealSheafData Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open scoped AlgebraicGeometry
universe u

theorem actual_degree_nine_threeP_quotient_line_eval
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X) (hL : L.eulerDegree k = 9)
    (hg : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2)
    (D : X.IdealSheafData) (hD : D.IsEffectiveCartier)
    (hd : hD.toInvertibleSheaf.eulerDegree k = -3) :
    Subsingleton (Cohomology (L.obj ⊗ D.sheaf) 1) ∧
      Module.finrank k Γ(L.obj,⊤) = 8 ∧
      Module.finrank k Γ(L.obj ⊗ D.sheaf,⊤) = 5 ∧
      Function.Surjective (D.subschemeι.pullbackSectionsLE L.obj ⊤ ⊤ D.subschemeι.preimage_top.ge) := by
  let : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  let : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  let : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
    TauCeti.AlgebraicGeometry.relativeDimensionLE_of_smoothOfRelativeDimension 1 (X ↘ Spec (.of k))
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 0
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 1
  let A := InvertibleSheaf.tensorProduct L hD.toInvertibleSheaf
  have hA : A.eulerDegree k = 6 := by
    change (InvertibleSheaf.tensorProduct L hD.toInvertibleSheaf).eulerDegree k = 6
    rw [InvertibleSheaf.eulerDegree_tensorProduct,hL,hd]
    norm_num
  have hLgt : 2 * (Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) - 2 <
      L.eulerDegree k := by rw [hg,hL]; norm_num
  have hAgt : 2 * (Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) - 2 <
      A.eulerDegree k := by rw [hg,hA]; norm_num
  let eA : A.obj ≅ L.obj ⊗ D.sheaf := InvertibleSheaf.tensorProductObjIso L hD.toInvertibleSheaf
  have hVan : Subsingleton (Cohomology A.obj 1) :=
    InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree A hAgt
  have hKer : Subsingleton (Cohomology (L.obj ⊗ D.sheaf) 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr eA 1).mp hVan
  have hL0 : Module.finrank k Γ(L.obj,⊤) = 8 := by
    have h := InvertibleSheaf.finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth L hLgt
    rw [hL,hg,Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections] at h
    omega
  have hA0 : Module.finrank k (Cohomology A.obj 0) = 5 := by
    have h := InvertibleSheaf.finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth A hAgt
    rw [hA,hg] at h
    omega
  have hTw0 : Module.finrank k Γ(L.obj ⊗ D.sheaf,⊤) = 5 :=
    (Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections k _).symm.trans
      ((Scheme.Modules.finrank_cohomology_congr k eA 0).symm.trans hA0)
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hEval : Function.Surjective
      (D.subschemeι.pullbackSectionsLE L.obj ⊤ ⊤ D.subschemeι.preimage_top.ge) :=
    D.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one E hKer
  exact ⟨hKer,hL0,hTw0,hEval⟩

end
end EPI.Incidence.Coble.SectionCurve
