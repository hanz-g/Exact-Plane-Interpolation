import BiranIIOriginalFirstGluedRelativeTauProjection
import BiranIIOriginalFirstGluedFixedTauDiscrimination

/-! Original relative first graph sections at the very same selected
point, separated by a ratio on their one actual native tau chart. -/
namespace BiranII.OriginalFirstRelativeSelectedRatioDiscrimination
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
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

open BiranII.OriginalFirstGluedGraphArrow
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedPhysicalTauChart
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)

local notation "sec" => (originalGluedRelativeGraphSection (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "chart" => (originalFirstGluedPhysicalTauChart (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
open BiranII.OriginalFirstGluedRelativeTauProjection BiranII.OriginalFirstGluedFixedTauDiscrimination
local notation "label" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))
local notation "Hτ" i:arg hx:arg => (HomogeneousLocalization.Away (grade (Jb i)) (monomialDegreeOne hx))

theorem actual_original_relative_same_chart_selected_points_ne (i : ι) (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (g₀ g₁ : Polynomial (A i) →+* R)
    (hJ₀ : (Jb i).map g₀ = Ideal.span ({g₀ Polynomial.X} : Set R))
    (hJ₁ : (Jb i).map g₁ = Ideal.span ({g₁ Polynomial.X} : Set R))
    (hreg₀ : IsLeftRegular (g₀ Polynomial.X)) (hreg₁ : IsLeftRegular (g₁ Polynomial.X))
    (t : R) (ht₀ : g₀ Polynomial.X = t) (ht₁ : g₁ Polynomial.X = t)
    (hk₀ : ∀ a : k, g₀ (Polynomial.C (algebraMap k (A i) a)) = algebraMap k R a)
    (hk₁ : ∀ a : k, g₁ (Polynomial.C (algebraMap k (A i) a)) = algebraMap k R a)
    (r : R →+* k)
    (hC₀ : RingHom.comp r (RingHom.comp g₀ Polynomial.C) = (label i).toRingHom)
    (hC₁ : RingHom.comp r (RingHom.comp g₁ Polynomial.C) = (label i).toRingHom)
    (b : Polynomial (A i)) (hb : b ∈ Jb i)
    (q₀ q₁ : R) (hq₀ : g₀ b = g₀ Polynomial.X * q₀) (hq₁ : g₁ b = g₁ Polynomial.X * q₁)
    (hne : r q₀ ≠ r q₁) :
    let s₀ : ↥(Spec (CommRingCat.of R)) :=
      Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k)
    sec i g₀ hx hJ₀ hreg₀ t ht₀ hk₀ s₀ ≠ sec i g₁ hx hJ₁ hreg₁ t ht₁ hk₁ s₀ := by
  let S : Scheme.{u} := Spec (CommRingCat.of R)
  let K : Scheme.{u} := Spec (CommRingCat.of k)
  let E : Scheme.{u} := pullback Pu (mu t)
  let B : Scheme.{u} := Zb
  let T : Type u := Hτ i hx
  let Q : Scheme.{u} := Spec (CommRingCat.of T)
  let z : ↥K := (⊥ : PrimeSpectrum k)
  let rp : K ⟶ S := Spec.map (CommRingCat.ofHom r)
  let m₀ : S ⟶ E := sec i g₀ hx hJ₀ hreg₀ t ht₀ hk₀
  let m₁ : S ⟶ E := sec i g₁ hx hJ₁ hreg₁ t ht₁ hk₁
  let pr : E ⟶ B := pullback.fst Pu (mu t)
  let a : Q ⟶ B := chart i hx
  let e₀ : T →+* R :=
    let _ : Algebra (Polynomial (A i)) R := g₀.toAlgebra
    (originalFirstGraphTauRingLift (v := v i) (π := π) (hv := hv i) (I := I) g₀ hx hJ₀ hreg₀).toRingHom
  let e₁ : T →+* R :=
    let _ : Algebra (Polynomial (A i)) R := g₁.toAlgebra
    (originalFirstGraphTauRingLift (v := v i) (π := π) (hv := hv i) (I := I) g₁ hx hJ₁ hreg₁).toRingHom
  let x₀ : K ⟶ Q := Spec.map (CommRingCat.ofHom (r.comp e₀))
  let x₁ : K ⟶ Q := Spec.map (CommRingCat.ofHom (r.comp e₁))
  have H₀ : (rp ≫ m₀) ≫ pr = x₀ ≫ a :=
    actual_original_relative_graph_point_projection_through_tau (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i g₀ hx hJ₀ hreg₀ t ht₀ hk₀ r
  have H₁ : (rp ≫ m₁) ≫ pr = x₁ ≫ a :=
    actual_original_relative_graph_point_projection_through_tau (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i g₁ hx hJ₁ hreg₁ t ht₁ hk₁ r
  have hpoint (m : S ⟶ E) (x : K ⟶ Q) (H : (rp ≫ m) ≫ pr = x ≫ a) :
      pr (m (rp z)) = a (x z) :=
    (congrArg (fun y : ↥E => pr y) (Scheme.Hom.comp_apply rp m z)).symm.trans
      ((Scheme.Hom.comp_apply (rp ≫ m) pr z).symm.trans
        ((congrArg (fun f : K ⟶ B => f z) H).trans (Scheme.Hom.comp_apply x a z)))
  have hphys : a (x₀ z) ≠ a (x₁ z) :=
    actual_original_glued_fixed_tau_ratio_discrimination (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i hx g₀ g₁ hJ₀ hJ₁ hreg₀ hreg₁ r hC₀ hC₁ b hb q₀ q₁ hq₀ hq₁ hne
  change m₀ (rp z) ≠ m₁ (rp z)
  intro h
  exact hphys ((hpoint m₀ x₀ H₀).symm.trans
    ((congrArg (fun y : ↥E => pr y) h).trans (hpoint m₁ x₁ H₁)))

end
end BiranII.OriginalFirstRelativeSelectedRatioDiscrimination
