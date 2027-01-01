import BiranIIOriginalFirstPhysicalSecondOwnMarkKernel

/-! Actual scheme pullback for the marked top-section map on the chosen affine target. -/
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

local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))



/-- Restrict a fixed affine scheme map once its raw Spec readback is known. -/
private theorem markedAppLE_isPullback
    {D X : Scheme.{u}} [IsAffine D] (mm : D ⟶ X) (V : X.affineOpens)
    (hwhole : (⊤ : D.Opens) ≤ mm ⁻¹ᵁ V.val)
    (hread : Spec.map (mm.appLE V.val ⊤ hwhole) ≫ V.property.fromSpec =
      D.isoSpec.inv ≫ mm) :
    IsPullback (Spec.map (mm.appLE V.val ⊤ hwhole)) D.isoSpec.inv
      V.property.fromSpec mm := by
  let C : CommRingCat.{u} := Γ(D, ⊤)
  let B : CommRingCat.{u} := Γ(X, V.val)
  let iv : Spec C ⟶ D := D.isoSpec.inv
  let vv : Spec B ⟶ X := V.property.fromSpec
  let zz : Spec C ⟶ Spec B := Spec.map (mm.appLE V.val ⊤ hwhole)
  let _ : IsIso iv := inferInstanceAs (IsIso D.isoSpec.inv)
  let _ : IsOpenImmersion iv := IsOpenImmersion.of_isIso iv
  let _ : IsOpenImmersion vv := V.property.isOpenImmersion_fromSpec
  have hV : vv.opensRange = V.val := V.property.opensRange_fromSpec
  have hD : iv.opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso iv
  have ho : mm ⁻¹ᵁ vv.opensRange = iv.opensRange := by
    rw [hV, hD]
    exact top_unique hwhole
  exact IsOpenImmersion.isPullback zz iv vv mm hread.symm ho

/-- The canonical top-section map of the actual marked section is Cartesian on
the same original chosen affine chart. The scheme and the mark are shared once. -/
theorem actual_second_affine_own_mark_spec_cartesian
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens) [IsAffine D.toScheme] :
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ physicalSecondReesBase R := pullback.snd Pu (mu t)
    let inc : D.toScheme ⟶ physicalSecondReesBase R := D.ι
    let X : Scheme.{u} := pullback pX inc
    ∀ (V : X.affineOpens) (a : Σ i, Marks i),
      let mm : D.toScheme ⟶ X := q t r M D a
      ∀ (hwhole : (⊤ : D.toScheme.Opens) ≤ mm ⁻¹ᵁ V.val),
        IsPullback (Spec.map (mm.appLE V.val ⊤ hwhole)) D.toScheme.isoSpec.inv
          V.property.fromSpec mm := by
  intro X₀ pX inc X V a mm hwhole
  have hread : Spec.map (mm.appLE V.val ⊤ hwhole) ≫ V.property.fromSpec =
      D.toScheme.isoSpec.inv ≫ mm :=
    actual_second_affine_own_mark_spec_readback (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M D V a hwhole
  exact markedAppLE_isPullback mm V hwhole hread

end
end BiranII.OriginalFirstPhysicalSecondOwnMarkCartesian
