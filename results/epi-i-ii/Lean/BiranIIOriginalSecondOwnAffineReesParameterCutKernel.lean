import BiranIIOriginalSecondOwnAffineReesParameterCutMap
import Mathlib.Algebra.Regular.Defs

/-! Surjectivity and exact principal kernel of the same physical Rees cut.
Only the kernel needs degreewise τ-regularity of the actual powers. -/
namespace BiranII.OriginalSecondOwnAffineReesParameterCutKernel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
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

variable (hI : I = ⨅ i, (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)





open BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalFirstPhysicalSecondOwnMarkSplit

open BiranII.OriginalFirstPhysicalSecondAffineRees

open BiranII.OriginalSecondOwnAffineReesParameterCutMap
open scoped BigOperators

private theorem same_rees_map_surjective
    {B Q : Type u} [CommRing B] [CommRing Q] (J : Ideal B) (f : B →+* Q)
    (g : reesAlgebra J →+* reesAlgebra (J.map f))
    (hf : Function.Surjective f) (hg : ∀ p₀, (g p₀).val = Polynomial.map f p₀.val) :
    Function.Surjective g := by
  classical
  intro p₀
  have hn (i : ℕ) : ∃ b ∈ J ^ i, f b = p₀.val.coeff i := by
    have h := (mem_reesAlgebra_iff _ _).mp p₀.property i
    rw [← Ideal.map_pow] at h
    exact (Ideal.mem_map_iff_of_surjective f hf).mp h
  choose b hb hbEq using hn
  let term (i : ℕ) : reesAlgebra J :=
    ⟨Polynomial.monomial i (b i), reesAlgebra.monomial_mem.mpr (hb i)⟩
  refine ⟨∑ i ∈ p₀.val.support, term i, ?_⟩
  calc
    _ = ∑ i ∈ p₀.val.support, g (term i) := map_sum g _ _
    _ = ∑ i ∈ p₀.val.support,
        (⟨Polynomial.monomial i (p₀.val.coeff i), reesAlgebra.monomial_coeff_mem p₀ i⟩ :
          reesAlgebra (J.map f)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Subtype.ext
      rw [hg]
      change Polynomial.map f (Polynomial.monomial i (b i)) = _
      rw [Polynomial.map_monomial, hbEq i]
    _ = p₀ := (reesAlgebra.as_sum_support p₀).symm

private theorem same_rees_parameter_map_kernel
    {B : Type u} [CommRing B] (J : Ideal B) (τ : B)
    (g : reesAlgebra J →+* reesAlgebra
      (J.map (Ideal.Quotient.mk (Ideal.span ({τ} : Set B)))))
    (hg : ∀ p₀, (g p₀).val = Polynomial.map (Ideal.Quotient.mk (Ideal.span ({τ} : Set B))) p₀.val)
    (hreg : ∀ n : ℕ, IsLeftRegular (Ideal.Quotient.mk (J ^ n) τ)) :
    RingHom.ker g = Ideal.span ({algebraMap B (reesAlgebra J) τ} : Set (reesAlgebra J)) := by
  classical
  let T : Ideal B := Ideal.span ({τ} : Set B)
  let s : reesAlgebra J := algebraMap B (reesAlgebra J) τ
  apply le_antisymm
  · intro p₀ hp₀
    have hpmap : Polynomial.map (Ideal.Quotient.mk T) p₀.val = 0 :=
      (hg p₀).symm.trans (congrArg
        (fun p : reesAlgebra (J.map (Ideal.Quotient.mk T)) => p.val) (RingHom.mem_ker.mp hp₀))
    have hn (i : ℕ) : ∃ b ∈ J ^ i, τ * b = p₀.val.coeff i := by
      have hCoef := congrArg (fun P : Polynomial (B ⧸ T) => P.coeff i) hpmap
      have hq : Ideal.Quotient.mk T (p₀.val.coeff i) = 0 := by
        simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using hCoef
      have hd : τ ∣ p₀.val.coeff i :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
      obtain ⟨b, hb⟩ := hd
      let qi : B →+* (B ⧸ J ^ i) := Ideal.Quotient.mk (J ^ i)
      have hmul : qi (τ * b) = 0 :=
        (congrArg qi hb.symm).trans (Ideal.Quotient.eq_zero_iff_mem.mpr
          ((mem_reesAlgebra_iff _ _).mp p₀.property i))
      have hc : qi τ * qi b = qi τ * 0 :=
        ((map_mul qi τ b).symm.trans hmul).trans (mul_zero _).symm
      have hb0 : qi b = 0 := hreg i hc
      exact ⟨b, Ideal.Quotient.eq_zero_iff_mem.mp hb0, hb.symm⟩
    choose b hb he using hn
    let term (i : ℕ) : reesAlgebra J :=
      ⟨Polynomial.monomial i (b i), reesAlgebra.monomial_mem.mpr (hb i)⟩
    have hterm (i : ℕ) : s * term i =
        ⟨Polynomial.monomial i (p₀.val.coeff i), reesAlgebra.monomial_coeff_mem p₀ i⟩ := by
      apply Subtype.ext
      change Polynomial.C τ * Polynomial.monomial i (b i) = _
      rw [Polynomial.C_mul_monomial, he i]
    apply Ideal.mem_span_singleton.mpr
    refine ⟨∑ i ∈ p₀.val.support, term i, ?_⟩
    calc
      p₀ = ∑ i ∈ p₀.val.support,
          (⟨Polynomial.monomial i (p₀.val.coeff i), reesAlgebra.monomial_coeff_mem p₀ i⟩ :
            reesAlgebra J) := reesAlgebra.as_sum_support p₀
      _ = ∑ i ∈ p₀.val.support, s * term i := Finset.sum_congr rfl (fun i _ => (hterm i).symm)
      _ = s * (∑ i ∈ p₀.val.support, term i) := (Finset.mul_sum _ _ _).symm
  · apply Ideal.span_le.mpr
    intro p₀ h
    have hs : p₀ = s := Set.mem_singleton_iff.mp h
    subst p₀
    apply RingHom.mem_ker.mpr
    apply Subtype.ext
    rw [hg]
    change Polynomial.map (Ideal.Quotient.mk T) (Polynomial.C τ) = 0
    have ht : Ideal.Quotient.mk T τ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self τ)
    rw [Polynomial.map_C, ht, map_zero]

theorem actual_original_second_own_affine_rees_parameter_cut_surjective
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
    ∀ V : X'.affineOpens,
      let B : CommRingCat.{u} := Γ(X', V.val)
      let cV : C ⟶ B := originalSecondOwnAffineBaseCoeff (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E V
      let J2 : Ideal B := originalFirstPhysicalSecondAffineIdeal (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      let JB : Ideal B := Ideal.span ({cV.hom (uE t)} : Set B)
      let f : B →+* (B ⧸ JB) := Ideal.Quotient.mk JB
      let g : reesAlgebra J2 →+* reesAlgebra (J2.map f) :=
        actualOriginalSecondOwnAffineReesParameterCutMap (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      Function.Surjective g := by
  intro S X₀ pX X' C uE V B cV J2 JB f g
  exact same_rees_map_surjective J2 f g Ideal.Quotient.mk_surjective
      (actual_original_second_own_affine_rees_parameter_cut_map_readback (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E V)

theorem actual_original_second_own_affine_rees_parameter_cut_kernel
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
    ∀ V : X'.affineOpens,
      let B : CommRingCat.{u} := Γ(X', V.val)
      let cV : C ⟶ B := originalSecondOwnAffineBaseCoeff (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E V
      let J2 : Ideal B := originalFirstPhysicalSecondAffineIdeal (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      let JB : Ideal B := Ideal.span ({cV.hom (uE t)} : Set B)
      let f : B →+* (B ⧸ JB) := Ideal.Quotient.mk JB
      let g : reesAlgebra J2 →+* reesAlgebra (J2.map f) :=
        actualOriginalSecondOwnAffineReesParameterCutMap (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      ∀ (_hreg : ∀ n : ℕ, IsLeftRegular (Ideal.Quotient.mk (J2 ^ n) (cV.hom (uE t)))),
        RingHom.ker g =
          Ideal.span ({algebraMap B (reesAlgebra J2) (cV.hom (uE t))} : Set (reesAlgebra J2)) := by
  intro S X₀ pX X' C uE V B cV J2 JB f g hreg
  exact same_rees_parameter_map_kernel J2 (cV.hom (uE t)) g
      (actual_original_second_own_affine_rees_parameter_cut_map_readback (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E V) hreg

end
end BiranII.OriginalSecondOwnAffineReesParameterCutKernel
