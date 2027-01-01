import BiranIIOriginalSecondCenterOwnAffinesCover
import BiranIIOriginalSecondCenterPhysicalParameterZeroMarks

/-! Pull back the actual own-open/off-support cover to the same physical
zero-parameter first family. These are the opens over which the original
second Rees Cartesian comparisons must be assembled. -/
namespace BiranII.OriginalSecondCenterPhysicalParameterZeroCover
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

local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))




open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open scoped BigOperators

local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSecondCenterOwnAffinesCover BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalPointedCoordinateGraph

theorem actual_original_second_center_own_affines_cover_over_parameter_zero
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
    let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
    let J : Ideal C := Ideal.span ({uE t} : Set C)
    let K : CommRingCat.{u} := CommRingCat.of (C ⧸ J)
    let j : C ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk J)
    let sZero : Spec K ⟶ E.toScheme := Spec.map j ≫ E.toScheme.isoSpec.inv
    let F : Scheme.{u} := pullback pE sZero
    let fCut : F ⟶ X' := pullback.fst pE sZero
    let J₂ : X'.IdealSheafData := Jcenter t r M E
    let Off : X'.Opens := ⟨(J₂.support : Set ↥X')ᶜ, J₂.support.isClosed.isOpen_compl⟩
    let J₀ : F.IdealSheafData := J₂.comap fCut
    let Off₀ : F.Opens := ⟨(J₀.support : Set ↥F)ᶜ, J₀.support.isClosed.isOpen_compl⟩
    let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := q t r M E
    ∀ (V : (Σ i, Marks i) → X'.affineOpens)
      (_hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V a).val)
      (_hOther : ∀ a b, b ≠ a → Disjoint ((V a).val : Set ↥X') (Set.range (qE b))),
      let W : (Σ i, Marks i) → F.Opens := fun a => fCut ⁻¹ᵁ (V a).val
      (fCut ⁻¹ᵁ Off = Off₀) ∧ (Off₀ ⊔ (⨆ a, W a) = ⊤) ∧
        ∀ a b, a ≠ b → W a ⊓ W b ≤ Off₀ := by
  intro S X₀ pX X' pE C uE J K j sZero F fCut J₂ Off J₀ Off₀ qE V hOwn hOther W
  have hOld :
      (Off ⊔ (⨆ a, (V a).val) = ⊤) ∧
        ∀ a b, a ≠ b → (V a).val ⊓ (V b).val ≤ Off :=
    actual_original_second_center_own_affines_cover_and_offsupport_overlap
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
  have hS : (J₀.support : Set ↥F) = fCut ⁻¹' (J₂.support : Set ↥X') :=
    congrArg (fun L : TopologicalSpace.Closeds ↥F => (L : Set ↥F))
      (Scheme.IdealSheafData.support_comap J₂ fCut)
  have hOff : fCut ⁻¹ᵁ Off = Off₀ := by
    apply TopologicalSpace.Opens.ext
    change fCut ⁻¹' (J₂.support : Set ↥X')ᶜ = (J₀.support : Set ↥F)ᶜ
    exact congrArg (fun U : Set ↥F => Uᶜ) hS.symm
  have hCover : (fCut ⁻¹ᵁ Off) ⊔ (⨆ a, W a) = ⊤ := by
    have h := congrArg (fun U : X'.Opens => fCut ⁻¹ᵁ U) hOld.1
    simpa only [Scheme.Hom.preimage_sup, Scheme.Hom.preimage_iSup,
      Scheme.Hom.preimage_top] using h
  refine ⟨hOff, (congrArg (fun U : F.Opens => U ⊔ (⨆ a, W a)) hOff.symm).trans hCover,
    ?_⟩
  intro a b hab
  have hInter : fCut ⁻¹ᵁ ((V a).val ⊓ (V b).val) ≤ fCut ⁻¹ᵁ Off :=
    fCut.preimage_mono (hOld.2 a b hab)
  change W a ⊓ W b ≤ fCut ⁻¹ᵁ Off at hInter
  exact hOff ▸ hInter

end
end BiranII.OriginalSecondCenterPhysicalParameterZeroCover
