import BiranIIOriginalFirstPhysicalSecondSelectedPrincipalBase

/-! Actual point-incidence for the selected branch images in the same original marked family. -/
namespace BiranII.OriginalFirstPhysicalSelectedBranchIncidence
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


/-- The point actually marked on the original open base belongs to the
inverse image of its selected branch, because its lift is the original section. -/
theorem actual_original_selected_branch_contains_restricted_mark
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens)
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ D) :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let inc : D.toScheme ⟶ S := D.ι
    let X : Scheme.{u} := pullback pX inc
    let xD : X ⟶ X₀ := pullback.fst pX inc
    let marks : (Σ i, Marks i) → (D.toScheme ⟶ X) := q t r M D
    let z : ↥D.toScheme := ⟨Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k), hs⟩
    ∀ (T : (Σ i, Marks i) → Scheme.{u})
      (j : ∀ a : Σ i, Marks i, T a ⟶ X₀)
      [_hOpen : ∀ a : Σ i, Marks i, IsOpenImmersion (j a)]
      (s : ∀ a : Σ i, Marks i, S ⟶ T a)
      (_hsame : ∀ a : Σ i, Marks i, s a ≫ j a = m t r M a),
      ∀ a : Σ i, Marks i, marks a z ∈ xD ⁻¹ᵁ (j a).opensRange := by
  intro S X₀ pX inc X xD marks z T j hOpen s hsame a
  let m₀ : S ⟶ X₀ := m t r M a
  have hm : marks a ≫ xD = inc ≫ m₀ :=
    (actual_original_first_physical_sigma_open_mark_projections (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M D a).1
  have hp : xD (marks a z) = m₀ (inc z) := by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun (morphism : D.toScheme ⟶ X₀) => morphism z) hm
  have hpt : j a (s a (inc z)) = m₀ (inc z) := by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun (morphism : S ⟶ X₀) => morphism (inc z)) (hsame a)
  change xD (marks a z) ∈ Set.range (j a)
  exact ⟨s a (inc z), hpt.trans hp.symm⟩

/-- Choose one common principal base and the corresponding actual isolating
affines inside the images of the given original selected branches. -/
theorem exists_original_selected_branch_isolations_over_principal_base
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = BiranII.OriginalPointedCoordinateGraph.parameterZero (k := k))
    (D : (physicalSecondReesBase R).Opens) (hD : D ≤ good t r M h0)
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ D) :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let inc : D.toScheme ⟶ S := D.ι
    let X : Scheme.{u} := pullback pX inc
    let xD : X ⟶ X₀ := pullback.fst pX inc
    let marks : (Σ i, Marks i) → (D.toScheme ⟶ X) := q t r M D
    let _z : ↥D.toScheme := ⟨Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k), hs⟩
    ∀ (T : (Σ i, Marks i) → Scheme.{u})
      (j : ∀ a : Σ i, Marks i, T a ⟶ X₀)
      [_hOpen : ∀ a : Σ i, Marks i, IsOpenImmersion (j a)]
      (s : ∀ a : Σ i, Marks i, S ⟶ T a)
      (_hsame : ∀ a : Σ i, Marks i, s a ≫ j a = m t r M a),
      ∃ (V : (Σ i, Marks i) → X.affineOpens) (δ : R),
        let E : (physicalSecondReesBase R).Opens := PrimeSpectrum.basicOpen δ
        ∃ (hED : E ≤ D), r δ ≠ 0 ∧ IsAffineOpen E ∧
          (∀ a, (V a).val ≤ xD ⁻¹ᵁ (j a).opensRange) ∧
          (∀ a, (⊤ : E.toScheme.Opens) ≤
            ((physicalSecondReesBase R).homOfLE hED ≫ marks a) ⁻¹ᵁ (V a).val) ∧
          (∀ a b, a ≠ b → Disjoint ((V a).val : Set ↥X) (Set.range (marks b))) := by
  intro S X₀ pX inc X xD marks z T j hOpen s hsame
  let U : (Σ i, Marks i) → X.Opens := fun a => xD ⁻¹ᵁ (j a).opensRange
  have hU : ∀ a : Σ i, Marks i, marks a z ∈ U a :=
    actual_original_selected_branch_contains_restricted_mark (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      t r M D hs T j s hsame
  exact exists_original_second_selected_isolations_over_principal_base (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    t r M h0 D hD hs U hU

end
end BiranII.OriginalFirstPhysicalSelectedBranchIncidence
