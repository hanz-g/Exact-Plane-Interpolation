import BiranIIOriginalFirstGraphTauRatios

/-! Test one ratio against one scalar at the selected residue point of the
actual physical first Rees tau chart. The chart, graph-lift and all
coordinate inputs stay fixed. -/
namespace BiranII.OriginalFirstTauSelectedRatioOpen
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalFirstReesGraphTauLift BiranII.OriginalFirstGraphTauRatios reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {k A R : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing R] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y) (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Jb" => (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))
local notation "G" => (grade Jb)
local notation "tau" => (Polynomial.X : Polynomial A)
local notation "H" hx:arg => (HomogeneousLocalization.Away G (monomialDegreeOne hx))
local notation "rat" => (originalFirstGraphTauRatio (v := v) (π := π) (hv := hv) (I := I))
local notation "ell" => (originalFirstGraphTauRingLift (v := v) (π := π) (hv := hv) (I := I))
local notation "chartCoeff" => fun (h : tau ∈ Jb) =>
  @algebraMap (Polynomial A) (H h) _ _
    (HomogeneousLocalization.algebra (R := Polynomial A) (A := reesAlgebra (Jb)) (ι := ℕ)
      G (Submonoid.powers (monomialDegreeOne h)))

theorem actual_original_first_tau_selected_ratio_basicOpen (g : Polynomial A →+* R)
    (hx : tau ∈ Jb) (hJ : (Jb).map g = Ideal.span ({g tau} : Set R))
    (hreg : IsLeftRegular (g tau)) (r : R →+* k) (rho : A →ₐ[k] k)
    (hC : r.comp (g.comp Polynomial.C) = rho.toRingHom)
    (b : Polynomial A) (hb : b ∈ Jb) (q : R) (hq : g b = g tau * q) (c : k) :
    let _ : Algebra (Polynomial A) R := g.toAlgebra
    let f : H hx →+* k := r.comp (ell g hx hJ hreg).toRingHom
    let z : H hx := rat hx b hb -
      chartCoeff hx (Polynomial.C (algebraMap k A c))
    Spec.map (CommRingCat.ofHom f) (⊥ : PrimeSpectrum k) ∈ PrimeSpectrum.basicOpen z ↔ r q ≠ c := by
  let _ : Algebra (Polynomial A) R := g.toAlgebra
  let e : H hx →ₐ[Polynomial A] R := ell g hx hJ hreg
  let f : H hx →+* k := r.comp e.toRingHom
  let b₁ : H hx := rat hx b hb
  let C₁ : Polynomial A := Polynomial.C (algebraMap k A c)
  let c₁ : H hx := chartCoeff hx C₁
  let p₀ : PrimeSpectrum k := ⊥
  have hr : e b₁ = q :=
    actual_original_first_graph_tau_ratio_of_coefficient (v := v) (π := π) (hv := hv)
      (I := I) g hx hJ hreg b hb q hq
  have hCoeff : e c₁ = g C₁ := e.commutes C₁
  have hConst : r (g C₁) = c :=
    (RingHom.congr_fun hC (algebraMap k A c)).trans
      ((rho.commutes c).trans (Algebra.algebraMap_self_apply c))
  have hdiff : f (b₁ - c₁) = r q - c :=
    (map_sub f b₁ c₁).trans
      (congrArg₂ (fun x y : k => x - y) (congrArg r hr)
        ((congrArg r hCoeff).trans hConst))
  let F : CommRingCat.of (H hx) ⟶ CommRingCat.of k := CommRingCat.ofHom f
  have hpoint : Spec.map F p₀ = PrimeSpectrum.comap f p₀ := Spec.map_apply F p₀
  let u : TopologicalSpace.Opens (PrimeSpectrum (H hx)) := PrimeSpectrum.basicOpen (b₁ - c₁)
  have hmem : ((Spec.map F p₀ : PrimeSpectrum (H hx)) ∈ u) ↔ (PrimeSpectrum.comap f p₀ ∈ u) :=
    Iff.of_eq (congrArg (fun x : PrimeSpectrum (H hx) => x ∈ u) hpoint)
  have hOpen : (PrimeSpectrum.comap f p₀ ∈ u) ↔
      (b₁ - c₁) ∉ (PrimeSpectrum.comap f p₀).asIdeal :=
    PrimeSpectrum.mem_basicOpen (b₁ - c₁) (PrimeSpectrum.comap f p₀)
  have hClosed : (b₁ - c₁) ∉ (PrimeSpectrum.comap f p₀).asIdeal ↔ r q ≠ c := by
    change f (b₁ - c₁) ∉ (⊥ : Ideal k) ↔ r q ≠ c
    simp only [Ideal.mem_bot, hdiff, sub_eq_zero]
  exact hmem.trans (hOpen.trans hClosed)

end
end BiranII.OriginalFirstTauSelectedRatioOpen
