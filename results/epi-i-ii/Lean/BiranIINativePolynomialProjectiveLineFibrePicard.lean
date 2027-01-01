import BiranIINativePolynomialProjectiveLinePicard
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-! A genuine restriction to a field-valued fibre detects every
Picard class on the actual projective line over the polynomial base.
The infinity ideal stays relative Cartier on the actual Cartesian
fibre, and its closed subscheme remains a section. Its inverse line
has degree one on that same fibre. -/
namespace BiranII.NativePolynomialProjectiveLineFibrePicard
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativePolynomialProjectiveLinePicard
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_polynomial_projective_line_picard_fibre_injective
    (k : Type u) [Field k]
    (g : Spec (.of k) ⟶ Spec (.of (Polynomial k))) :
    let R := Polynomial k
    let j : projectiveLine k ⟶ projectiveLine R :=
      @projectiveLine.baseChangeProjection R _ k _ (Spec.preimage g).hom.toAlgebra
    Function.Injective (LineBundleClass.pullback j) := by
  classical
  intro R j
  let P := projectiveLine R
  let Y := projectiveLine k
  let p : P ⟶ Spec (.of R) := P ↘ Spec (.of R)
  let q : Y ⟶ Spec (.of k) := Y ↘ Spec (.of k)
  let s := projectiveLine.infinitySection R
  let I := s.ker
  let K := I.comap j
  obtain ⟨hI,_hInt,hGen⟩ := actual_native_polynomial_projective_line_picard_generator k
  have hs : s ≫ p = 𝟙 (Spec (.of R)) := projectiveLine.infinitySection_over R
  let _ : IsClosedImmersion s := s.isClosedImmersion_of_comp_eq_id hs
  let _ : SmoothOfRelativeDimension 1 p :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (projectiveLine R ↘ Spec (.of R)))
  let _ : IsSeparated p := inferInstanceAs (IsSeparated (projectiveLine R ↘ Spec (.of R)))
  let _ : IsIso (I.subschemeι ≫ p) := s.isIso_ker_subschemeι_comp hs
  have hRel : I.IsRelativeEffectiveCartier p :=
    Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension (f := p) s hs
  have H : IsPullback j q p g := (projectiveLine.isPullback_baseChangeProjection_of_spec R g).flip
  have hK : K.IsEffectiveCartier := (hRel.comap_of_isPullback H).1
  let _ : IsIso (K.subschemeι ≫ q) := I.isIso_comap_subschemeι_comp_of_isPullback H
  let _ : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial Y).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial Y).obj 0
  let _ : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial Y).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial Y).obj 1
  let A : LineBundleClass P := (mk hI.toInvertibleSheaf)⁻¹
  let B : LineBundleClass Y := (mk hK.toInvertibleSheaf)⁻¹
  have hB : eulerDegree k B = 1 :=
    hK.eulerDegree_inv_mk_toInvertibleSheaf_eq_one_of_isIso k K
  have hPull : LineBundleClass.pullback j A = B := by
    change LineBundleClass.pullback j (mk hI.toInvertibleSheaf)⁻¹ =
      (mk hK.toInvertibleSheaf)⁻¹
    rw [pullback_inv,hI.pullback_mk_toInvertibleSheaf hK]
  intro c d hcd
  obtain ⟨n,hn⟩ := hGen c
  obtain ⟨m,hm⟩ := hGen d
  change c = A ^ n at hn
  change d = A ^ m at hm
  rw [hn,hm] at hcd
  simp only [pullback_zpow,hPull] at hcd
  have hnm := congrArg (eulerDegree k) hcd
  simp only [eulerDegree_zpow_of_isIntegral,hB,mul_one] at hnm
  rw [hn,hm,hnm]

end
end BiranII.NativePolynomialProjectiveLineFibrePicard
