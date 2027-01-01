import BiranIIOriginalFirstGluedPhysicalTauChart
import BiranIIOriginalFirstTauSelectedRatioOpen

/-! Two lifts of the same true physical tau chart have distinct images in the
same glued scheme whenever their values of one original ratio differ at the
same selected residue point. No global roster or abstract chart is used. -/
namespace BiranII.OriginalFirstGluedFixedTauDiscrimination
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstReesGraphTauLift reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

open BiranII.OriginalFirstGluedPhysicalTauChart BiranII.OriginalFirstTauSelectedRatioOpen
open BiranII.OriginalFirstGraphTauRatios BiranII.OriginalSurfaceAffineLabel
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "chart" => (originalFirstGluedPhysicalTauChart (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "Hτ" i:arg hx:arg => (HomogeneousLocalization.Away (grade (Jb i)) (monomialDegreeOne hx))
local notation "label" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))
local notation "chartCoeff" => fun (i : ι) (h : (Polynomial.X : Polynomial (A i)) ∈ Jb i) =>
  @algebraMap (Polynomial (A i)) (Hτ i h) _ _
    (HomogeneousLocalization.algebra (R := Polynomial (A i)) (A := reesAlgebra (Jb i)) (ι := ℕ)
      (grade (Jb i)) (Submonoid.powers (monomialDegreeOne h)))

theorem actual_original_glued_fixed_tau_ratio_discrimination (i : ι) (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (g₀ g₁ : Polynomial (A i) →+* R)
    (hJ₀ : (Jb i).map g₀ = Ideal.span ({g₀ Polynomial.X} : Set R))
    (hJ₁ : (Jb i).map g₁ = Ideal.span ({g₁ Polynomial.X} : Set R))
    (hreg₀ : IsLeftRegular (g₀ Polynomial.X)) (hreg₁ : IsLeftRegular (g₁ Polynomial.X))
    (r : R →+* k)
    (hC₀ : RingHom.comp r (RingHom.comp g₀ Polynomial.C) = (label i).toRingHom)
    (hC₁ : RingHom.comp r (RingHom.comp g₁ Polynomial.C) = (label i).toRingHom)
    (b : Polynomial (A i)) (hb : b ∈ Jb i)
    (q₀ q₁ : R) (hq₀ : g₀ b = g₀ Polynomial.X * q₀) (hq₁ : g₁ b = g₁ Polynomial.X * q₁)
    (hne : r q₀ ≠ r q₁) :
    let e₀ : Hτ i hx →+* R :=
      let _ : Algebra (Polynomial (A i)) R := g₀.toAlgebra
      (originalFirstGraphTauRingLift (v := v i) (π := π) (hv := hv i) (I := I) g₀ hx hJ₀ hreg₀).toRingHom
    let e₁ : Hτ i hx →+* R :=
      let _ : Algebra (Polynomial (A i)) R := g₁.toAlgebra
      (originalFirstGraphTauRingLift (v := v i) (π := π) (hv := hv i) (I := I) g₁ hx hJ₁ hreg₁).toRingHom
    let x₀ : ↥(Spec (CommRingCat.of (Hτ i hx))) :=
      Spec.map (CommRingCat.ofHom (r.comp e₀)) (⊥ : PrimeSpectrum k)
    let x₁ : ↥(Spec (CommRingCat.of (Hτ i hx))) :=
      Spec.map (CommRingCat.ofHom (r.comp e₁)) (⊥ : PrimeSpectrum k)
    chart i hx x₀ ≠ chart i hx x₁ := by
  let T : Type u := Hτ i hx
  let e₀ : T →+* R :=
    let _ : Algebra (Polynomial (A i)) R := g₀.toAlgebra
    (originalFirstGraphTauRingLift (v := v i) (π := π) (hv := hv i) (I := I) g₀ hx hJ₀ hreg₀).toRingHom
  let e₁ : T →+* R :=
    let _ : Algebra (Polynomial (A i)) R := g₁.toAlgebra
    (originalFirstGraphTauRingLift (v := v i) (π := π) (hv := hv i) (I := I) g₁ hx hJ₁ hreg₁).toRingHom
  let x₀ : PrimeSpectrum T := Spec.map (CommRingCat.ofHom (r.comp e₀)) (⊥ : PrimeSpectrum k)
  let x₁ : PrimeSpectrum T := Spec.map (CommRingCat.ofHom (r.comp e₁)) (⊥ : PrimeSpectrum k)
  let a : Spec (CommRingCat.of T) ⟶ Zb := chart i hx
  let z : T := originalFirstGraphTauRatio (v := v i) (π := π) (hv := hv i) (I := I) hx b hb - chartCoeff i hx (Polynomial.C (algebraMap k (A i) (r q₀)))
  let U : TopologicalSpace.Opens (PrimeSpectrum T) := PrimeSpectrum.basicOpen z
  have memb₀ : x₀ ∈ U ↔ r q₀ ≠ r q₀ :=
    actual_original_first_tau_selected_ratio_basicOpen (v := v i) (π := π) (hv := hv i) (I := I)
      g₀ hx hJ₀ hreg₀ r (label i) hC₀ b hb q₀ hq₀ (r q₀)
  have memb₁ : x₁ ∈ U ↔ r q₁ ≠ r q₀ :=
    actual_original_first_tau_selected_ratio_basicOpen (v := v i) (π := π) (hv := hv i) (I := I)
      g₁ hx hJ₁ hreg₁ r (label i) hC₁ b hb q₁ hq₁ (r q₀)
  let _ : IsOpenImmersion a :=
    actual_original_first_glued_physical_tau_open (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i hx
  change a x₀ ≠ a x₁
  intro h
  have hEq : x₀ = x₁ := a.isOpenEmbedding.injective h
  have hU : (x₀ ∈ U) = (x₁ ∈ U) := congrArg (fun x : PrimeSpectrum T => x ∈ U) hEq
  have ht : x₁ ∈ U := memb₁.mpr (Ne.symm hne)
  exact (memb₀.mp (Eq.mpr hU ht)) rfl

end
end BiranII.OriginalFirstGluedFixedTauDiscrimination
