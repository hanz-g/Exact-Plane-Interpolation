import BiranIIOriginalFirstPhysicalSelectedBranchIncidence
import BiranIIOriginalFirstPhysicalSecondPrincipalRefinementMarks
import BiranIIOriginalFirstPhysicalSecondSelectedRangeRefinement

/-! All original marks use one actual principal base and one affine in each
selected branch, with the same marking and no foreign restrictions. -/
namespace BiranII.OriginalFirstPhysicalSelectedPrincipalAffines
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSecondSelectedPrincipalBase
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

local notation "m" => (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI)
  (avoid := avoid) (owns := owns))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))



local notation "good" => (originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPhysicalSelectedBranchIncidence
open BiranII.OriginalFirstPhysicalSecondBaseRefinement
open BiranII.OriginalFirstPhysicalSecondPrincipalAffineRefinement
open BiranII.OriginalFirstPhysicalSecondPrincipalRefinementMarks
open BiranII.OriginalFirstPhysicalSecondSelectedRangeRefinement

theorem exists_original_selected_branch_actual_affines_on_same_principal_base
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t =
      BiranII.OriginalPointedCoordinateGraph.parameterZero (k := k))
    (D : (physicalSecondReesBase R).Opens) (hD : D ≤ good t r M h0)
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ D) :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    ∀ (T : (Σ i, Marks i) → Scheme.{u})
      (j : ∀ a : Σ i, Marks i, T a ⟶ X₀) [_hOpen : ∀ a : Σ i, Marks i, IsOpenImmersion (j a)]
      (s : ∀ a : Σ i, Marks i, S ⟶ T a)
      (_hsame : ∀ a : Σ i, Marks i, s a ≫ j a = m t r M a),
      ∃ δ : R,
        let E : (physicalSecondReesBase R).Opens := PrimeSpectrum.basicOpen δ
        let X' : Scheme.{u} := pullback pX E.ι
        let xE : X' ⟶ X₀ := pullback.fst pX E.ι
        ∃ _hED : E ≤ D, r δ ≠ 0 ∧ IsAffineOpen E ∧
          ∃ V' : (Σ i, Marks i) → X'.affineOpens,
            (∀ a, (V' a).val ≤ xE ⁻¹ᵁ (j a).opensRange) ∧
            (∀ a, (⊤ : E.toScheme.Opens) ≤ (q t r M E a) ⁻¹ᵁ (V' a).val) ∧
            (∀ a b, b ≠ a →
              Disjoint ((V' a).val : Set ↥X') (Set.range (q t r M E b))) := by
  intro S X₀ pX T j hOpen s hsame
  obtain ⟨V, δ, hED, hδ, hAff, hRange, hOwn, hOther⟩ :=
    exists_original_selected_branch_isolations_over_principal_base
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 D hD hs T j s hsame
  let E : (physicalSecondReesBase R).Opens := PrimeSpectrum.basicOpen δ
  let X : Scheme.{u} := pullback pX D.ι
  let X' : Scheme.{u} := pullback pX E.ι
  let xE : X' ⟶ X₀ := pullback.fst pX E.ι
  let β : X' ⟶ X :=
    originalFirstPhysicalSecondBaseRefinement (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      t hED
  let V' : (Σ i, Marks i) → X'.affineOpens := fun a =>
    ⟨β ⁻¹ᵁ (V a).val,
      actual_original_second_principal_refinement_preimage_affine
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t D δ hED (V a)⟩
  have hRange' (a : Σ i, Marks i) : (V' a).val ≤ xE ⁻¹ᵁ (j a).opensRange :=
    actual_original_second_selected_range_on_refinement
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t hED (V a) (j a) (hRange a)
  have hMarks' (a : Σ i, Marks i) :
      ((⊤ : E.toScheme.Opens) ≤ (q t r M E a) ⁻¹ᵁ (V' a).val) ∧
        (∀ b : Σ i, Marks i, b ≠ a →
          Disjoint ((V' a).val : Set ↥X') (Set.range (q t r M E b))) :=
    actual_original_second_principal_refinement_same_marks
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M D δ hED (V a) a
      (hOwn a) (fun b hb => hOther a b (Ne.symm hb))
  exact ⟨δ, hED, hδ, hAff, V', hRange', fun a => (hMarks' a).1,
    fun a b hab => (hMarks' a).2 b hab⟩

end
end BiranII.OriginalFirstPhysicalSelectedPrincipalAffines
