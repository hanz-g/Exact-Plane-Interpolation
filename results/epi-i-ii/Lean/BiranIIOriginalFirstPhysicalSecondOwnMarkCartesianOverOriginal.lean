import BiranIIOriginalFirstPhysicalSecondOwnMarkCartesian

/-! Pasting on the actual original marked base after its fixed affine appLE lift. -/
namespace BiranII.OriginalFirstPhysicalSecondOwnMarkCartesian
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSecondOwnMarkKernel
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



/-- The original affine marked graph over the same unrefined original base. -/
theorem actual_second_affine_own_mark_spec_cartesian_over_original
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens) [IsAffine D.toScheme] :
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ physicalSecondReesBase R := pullback.snd Pu (mu t)
    let inc : D.toScheme ⟶ physicalSecondReesBase R := D.ι
    let X : Scheme.{u} := pullback pX inc
    let xD : X ⟶ X₀ := pullback.fst pX inc
    ∀ (V : X.affineOpens) (a : Σ i, Marks i),
      let mm : D.toScheme ⟶ X := q t r M D a
      let mm₀ : Spec (CommRingCat.of R) ⟶ X₀ := m t r M a
      ∀ (hwhole : (⊤ : D.toScheme.Opens) ≤ mm ⁻¹ᵁ V.val),
        IsPullback (Spec.map (mm.appLE V.val ⊤ hwhole))
          (D.toScheme.isoSpec.inv ≫ inc) (V.property.fromSpec ≫ xD) mm₀ := by
  intro X₀ pX inc X xD V a mm mm₀ hwhole
  let C : CommRingCat.{u} := Γ(D.toScheme, ⊤)
  let B : CommRingCat.{u} := Γ(X, V.val)
  let htop : Spec C ⟶ Spec B := Spec.map (mm.appLE V.val ⊤ hwhole)
  let iv : Spec C ⟶ D.toScheme := D.toScheme.isoSpec.inv
  let vv : Spec B ⟶ X := V.property.fromSpec
  have Htop : IsPullback htop iv vv mm :=
    actual_second_affine_own_mark_spec_cartesian (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M D V a hwhole
  have Hbase : IsPullback mm inc xD mm₀ :=
    actual_original_first_physical_sigma_open_mark_cartesian (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M D a
  exact Htop.paste_vert Hbase

end
end BiranII.OriginalFirstPhysicalSecondOwnMarkCartesian
