import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard

/-! Picard generation on the actual projective line over the
polynomial affine base occurring in a Hirzebruch surface. The
boundary is its actual infinity section, an integral effective
Cartier divisor, and its complement is the actual two-dimensional
affine polynomial chart. No supplied Picard basis is used. -/
namespace BiranII.NativePolynomialProjectiveLinePicard
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_polynomial_projective_line_picard_generator
    (k : Type u) [Field k] :
    let R := Polynomial k
    let P := projectiveLine R
    let s := projectiveLine.infinitySection R
    let I := s.ker
    ∃ hI : I.IsEffectiveCartier,
      IsIntegral I.subscheme ∧
      ∀ c : LineBundleClass P, ∃ n : ℤ, c = ((mk hI.toInvertibleSheaf)⁻¹)^n := by
  classical
  intro R P s I
  let π : P ⟶ Spec (.of R) := P ↘ Spec (.of R)
  let _ : IsDomain R := inferInstanceAs (IsDomain (Polynomial k))
  let _ : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (Polynomial k))
  let _ : IsRegularRing R := inferInstanceAs (IsRegularRing (Polynomial k))
  let _ : IsIntegral P := inferInstanceAs (IsIntegral (projectiveLine R))
  let _ : SmoothOfRelativeDimension 1 π :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (projectiveLine R ↘ Spec (.of R)))
  let _ : IsProper π := inferInstanceAs (IsProper (projectiveLine R ↘ Spec (.of R)))
  let _ : IsNoetherian P := isNoetherian_of_finiteType π
  have hFact (x : P) : UniqueFactorizationMonoid (P.presheaf.stalk x) := by
    let _ : IsRegularLocalRing (P.presheaf.stalk x) :=
      inferInstanceAs (IsRegularLocalRing ((projectiveLine R).presheaf.stalk x))
    infer_instance
  let _ : ∀ x : P, UniqueFactorizationMonoid (P.presheaf.stalk x) := hFact
  have hSec : s ≫ π = 𝟙 (Spec (.of R)) := projectiveLine.infinitySection_over R
  let _ : IsClosedImmersion s := s.isClosedImmersion_of_comp_eq_id hSec
  have hRel : I.IsRelativeEffectiveCartier π :=
    Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension (f := π) s hSec
  let hI : I.IsEffectiveCartier := hRel.1
  let _ : IsIso (I.subschemeι ≫ π) := s.isIso_ker_subschemeι_comp hSec
  let _ : IsIntegral I.subscheme := IsIntegral.of_isIso (asIso (I.subschemeι ≫ π)).inv
  let j : Spec (.of (Polynomial R)) ⟶ P := projectiveLine.polynomialChartι R 0
  let _ : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (projectiveLine.polynomialChartι R 0))
  let U : P.Opens := I.support.compl
  have hsupp : (I.support : Set P) = Set.range s :=
    s.support_ker.trans s.isClosedEmbedding.isClosed_range.closure_eq
  have hRange : Set.range j = (U : Set P) := by
    change Set.range j = (I.support : Set P)ᶜ
    rw [hsupp]
    change Set.range (projectiveLine.polynomialChartι R 0) =
      (Set.range (projectiveLine.infinitySection R))ᶜ
    rw [projectiveLine.range_infinitySection,compl_compl]
  let eU : Spec (.of (Polynomial R)) ≅ U.toScheme :=
    IsOpenImmersion.isoOfRangeEq j U.ι (hRange.trans U.range_ι.symm)
  have hFac : eU.hom ≫ U.ι = j :=
    IsOpenImmersion.isoOfRangeEq_hom_fac j U.ι (hRange.trans U.range_ι.symm)
  let _ : UniqueFactorizationMonoid (Polynomial R) :=
    inferInstanceAs (UniqueFactorizationMonoid (Polynomial (Polynomial k)))
  let _ : Subsingleton (LineBundleClass (Spec (.of (Polynomial R)))) :=
    LineBundleClass.subsingleton_spec (R := CommRingCat.of (Polynomial R))
  refine ⟨hI,inferInstance,?_⟩
  intro c
  have hj : LineBundleClass.pullback j c = 1 := Subsingleton.elim _ _
  have hPull : LineBundleClass.pullback eU.hom (LineBundleClass.pullback U.ι c) = 1 := by
    rw [LineBundleClass.pullback_comp,hFac,hj]
  have hU : LineBundleClass.pullback U.ι c = 1 := by
    have hInv := congrArg (LineBundleClass.pullback eU.inv) hPull
    rw [LineBundleClass.pullback_comp,eU.inv_hom_id,LineBundleClass.pullback_id,
      LineBundleClass.pullback_one] at hInv
    exact hInv
  obtain ⟨n,hn⟩ := (hI.pullback_compl_eq_one_iff c).mp hU
  exact ⟨n,hn.symm⟩

end
end BiranII.NativePolynomialProjectiveLinePicard
