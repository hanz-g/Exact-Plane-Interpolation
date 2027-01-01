import BiranIIOriginalFirstPhysicalSecondOwnMarkSplit
import BiranIIOriginalPrincipalRatioGraph

/-! Actual second Rees projection is an isomorphism off the original second
center on each selected affine; only the generic affine Rees ring lemma is reused. -/
namespace BiranII.OriginalSecondOwnAffineReesOffCenterIso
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

open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalAbsoluteFirstCenterOffSupportProj
open reesAlgebra

local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_second_own_affine_rees_off_center_isIso
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (E : (physicalSecondReesBase R).Opens) :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    let J : X'.IdealSheafData := Jcenter t r M E
    let Off : X'.Opens := ⟨(J.support : Set ↥X')ᶜ, J.support.isClosed.isOpen_compl⟩
    ∀ V : X'.affineOpens,
      let B : CommRingCat.{u} := Γ(X', V.val)
      let incV : Spec B ⟶ X' := (show IsAffineOpen V.val from V.property).fromSpec
      let J2 : Ideal B := originalFirstPhysicalSecondAffineIdeal (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      let projV : Proj (grade J2) ⟶ Spec B := Proj.toSpecCoeff (R := B) (grade J2)
      ∀ (O : X'.Opens) (_hOff : O ≤ Off),
        IsIso (projV ∣_ (incV ⁻¹ᵁ O)) := by
  intro S X₀ pX X' J Off V B incV J2 projV O hOff
  apply actual_affine_rees_restrict_isIso_of_disjoint_zero_locus J2
  apply Set.disjoint_left.mpr
  intro z hz hJ2
  have hzo : incV z ∈ O := hz
  have hAway : incV z ∉ (J.support : Set ↥X') := hOff hzo
  have hV : IsAffineOpen V.val := V.property
  have hImage : Set.range incV = (V.val : Set ↥X') := hV.range_fromSpec
  have hzV : incV z ∈ V.val :=
    (congrArg (fun U : Set ↥X' => incV z ∈ U) hImage).mp ⟨z, rfl⟩
  have hZ : incV ⁻¹' X'.zeroLocus (U := V.val) (J2 : Set B) =
      PrimeSpectrum.zeroLocus (J2 : Set B) :=
    hV.fromSpec_preimage_zeroLocus (J2 : Set B)
  have hzZ : incV z ∈ X'.zeroLocus (U := V.val) (J.ideal V) := by
    change z ∈ incV ⁻¹' X'.zeroLocus (U := V.val) (J2 : Set B)
    exact (congrArg (fun U : Set ↥(Spec B) => z ∈ U) hZ).mpr hJ2
  exact hAway ((Scheme.IdealSheafData.mem_support_iff_of_mem (I := J) (U := V) hzV).mpr hzZ)

end
end BiranII.OriginalSecondOwnAffineReesOffCenterIso
