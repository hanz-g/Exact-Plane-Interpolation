import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-! The fixed fibre class needed by Paper II Lemma 10.4 is read
from two actual distinct rational sections of the true projective
line. Their total pullbacks along an integral dominant ruling are
disjoint effective Cartier divisors and have one identical negative
twisting module. This also works after blowing up points on those
fibres: no false strict-transform or flat-fibre hypothesis is used. -/
namespace BiranII.NativeProjectiveLineRulingFibres
open AlgebraicGeometry CategoryTheory Polynomial TopologicalSpace AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_projective_line_rational_point_ideal
    (k : Type u) [Field k]
    (s : Spec (.of k) ⟶ projectiveLine k)
    (hs : s ≫ (projectiveLine k ↘ Spec (.of k)) = 𝟙 _) :
    s.ker.IsEffectiveCartier ∧
    Nonempty (Proj.twistingSheaf
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (-1) ≅ s.ker.sheaf) := by
  let P := projectiveLine k
  let π : P ⟶ Spec (.of k) := P ↘ Spec (.of k)
  let _ : IsClosedImmersion s := s.isClosedImmersion_of_comp_eq_id hs
  let _ : IsIso (s.ker.subschemeι ≫ π) := s.isIso_ker_subschemeι_comp hs
  have hI : s.ker.IsEffectiveCartier :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      (s := s) (f := π) (hs := hs)).isEffectiveCartier
  let _ : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial P).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial P).obj 0
  let _ : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial P).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial P).obj 1
  have hDeg : hI.toInvertibleSheaf.eulerDegree k = -1 :=
    hI.eulerDegree_toInvertibleSheaf_eq_neg_one_of_isIso k s.ker
  obtain ⟨e⟩ := (projectiveLine.nonempty_iso_twistingSheaf_iff k hI.toInvertibleSheaf (-1)).mpr hDeg
  exact ⟨hI,⟨e.symm ≪≫ eqToIso hI.toInvertibleSheaf_obj⟩⟩

def nativeRulingZeroSection (k : Type u) [Field k] : Spec (.of k) ⟶ projectiveLine k :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))) ≫ projectiveLine.polynomialChartι k 0

theorem actual_native_ruling_zero_section_over (k : Type u) [Field k] :
    nativeRulingZeroSection k ≫ (projectiveLine k ↘ Spec (.of k)) = 𝟙 _ := by
  rw [nativeRulingZeroSection,Category.assoc,projectiveLine.polynomialChartι_over,← Spec.map_comp]
  rw [← Spec.map_id (.of k)]
  congr 1
  ext c
  simp

theorem actual_native_projective_line_two_ruling_fibres
    (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ projectiveLine k) [IsDominant f] :
    let I := (nativeRulingZeroSection k).ker.comap f
    let J := (projectiveLine.infinitySection k).ker.comap f
    let Q := (Scheme.Modules.pullback f).obj (Proj.twistingSheaf
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (-1))
    I.IsEffectiveCartier ∧ J.IsEffectiveCartier ∧
      Disjoint (I.support : Set ↥X) (J.support : Set ↥X) ∧
      Nonempty (Q ≅ I.sheaf) ∧ Nonempty (Q ≅ J.sheaf) ∧ Nonempty (I.sheaf ≅ J.sheaf) := by
  intro I J Q
  let s := nativeRulingZeroSection k
  let t := projectiveLine.infinitySection k
  have hs : s ≫ (projectiveLine k ↘ Spec (.of k)) = 𝟙 _ :=
    actual_native_ruling_zero_section_over k
  have ht : t ≫ (projectiveLine k ↘ Spec (.of k)) = 𝟙 _ :=
    projectiveLine.infinitySection_over k
  let _ : IsClosedImmersion s := s.isClosedImmersion_of_comp_eq_id hs
  let _ : IsClosedImmersion t := t.isClosedImmersion_of_comp_eq_id ht
  obtain ⟨hS,⟨eS⟩⟩ := actual_native_projective_line_rational_point_ideal k s hs
  obtain ⟨hT,⟨eT⟩⟩ := actual_native_projective_line_rational_point_ideal k t ht
  have hI : I.IsEffectiveCartier := hS.comap_of_isDominant f
  have hJ : J.IsEffectiveCartier := hT.comap_of_isDominant f
  have hSset : (s.ker.support : Set ↥(projectiveLine k)) = Set.range s :=
    (Scheme.Hom.support_ker s).trans s.isClosedEmbedding.isClosed_range.closure_eq
  have hTset : (t.ker.support : Set ↥(projectiveLine k)) = Set.range t :=
    (Scheme.Hom.support_ker t).trans t.isClosedEmbedding.isClosed_range.closure_eq
  have hBaseDisj : Disjoint (s.ker.support : Set ↥(projectiveLine k))
      (t.ker.support : Set ↥(projectiveLine k)) := by
    rw [hSset,hTset]
    apply Set.disjoint_left.mpr
    rintro z ⟨x,rfl⟩ ⟨y,hy⟩
    have h : s x ∈ Set.range (projectiveLine.polynomialChartι k 0) :=
      ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))) x,rfl⟩
    exact projectiveLine.infinitySection_notMem_range_polynomialChartι k y (hy.symm ▸ h)
  have hDisj : Disjoint (I.support : Set ↥X) (J.support : Set ↥X) := by
    change Disjoint ((s.ker.comap f).support : Set ↥X) ((t.ker.comap f).support : Set ↥X)
    simp only [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage]
    exact Set.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp hBaseDisj hx hy
  let _ : IsIso (s.ker.pullbackSheafHom f) := s.ker.isIso_pullbackSheafHom f hS hI
  let _ : IsIso (t.ker.pullbackSheafHom f) := t.ker.isIso_pullbackSheafHom f hT hJ
  let fI : Q ≅ I.sheaf :=
    (Scheme.Modules.pullback f).mapIso eS ≪≫ asIso (s.ker.pullbackSheafHom f)
  let fJ : Q ≅ J.sheaf :=
    (Scheme.Modules.pullback f).mapIso eT ≪≫ asIso (t.ker.pullbackSheafHom f)
  exact ⟨hI,hJ,hDisj,⟨fI⟩,⟨fJ⟩,⟨fI.symm ≪≫ fJ⟩⟩

end
end BiranII.NativeProjectiveLineRulingFibres
