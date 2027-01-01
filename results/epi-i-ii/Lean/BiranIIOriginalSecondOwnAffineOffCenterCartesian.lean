import BiranIISecondOwnAffineOffCenterCartesianRigid
import AuditBiranIIOriginalSecondOwnAffineReesOffCenterIsoRigidLiteral
import Mathlib.AlgebraicGeometry.Restrict

/-! The actual original own-affine second Rees mixed square over both the
original ambient first family and the true affine open. -/
namespace BiranII.OriginalSecondOwnAffineOffCenterCartesian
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

open BiranII.OriginalSecondOwnAffineReesOffCenterIso BiranII.OpenChartOffSupportSeam

open BiranII.SecondOwnAffineOffCenterCartesianRigid

theorem actual_original_second_own_affine_rees_mixed_square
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
      let _incV : Spec B ⟶ X' := (show IsAffineOpen V.val from V.property).fromSpec
      let J2 : Ideal B := originalFirstPhysicalSecondAffineIdeal (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      let projV : Proj (grade J2) ⟶ Spec B := Proj.toSpecCoeff (R := B) (grade J2)
      let hAff : IsAffineOpen V.val := V.property
      let _ : IsAffine V.val.toScheme := hAff
      let bV : Proj (grade J2) ⟶ V.val.toScheme := projV ≫ hAff.isoSpec.inv
      let bX : Proj (grade J2) ⟶ X' :=
        originalFirstPhysicalSecondAffineProjection (π := π) (A := A) (v := v) (hv := hv)
          (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      ∀ (O : X'.Opens) (_hOff : O ≤ Off) (hV : O ≤ V.val),
        ∃ γ : O.toScheme ⟶ Proj (grade J2),
          IsPullback γ (𝟙 O.toScheme) bX O.ι ∧
          IsPullback γ (𝟙 O.toScheme) bV (X'.homOfLE hV) := by
  intro S X₀ pX X' J Off V B incV J2 projV hAff _hIsoAff bV bX O hOff hV
  let _ : IsOpenImmersion incV := inferInstanceAs (IsOpenImmersion hAff.fromSpec)
  have hRange : O ≤ incV.opensRange :=
    hAff.opensRange_fromSpec.symm ▸ hV
  have hIso : IsIso (projV ∣_ (incV ⁻¹ᵁ O)) := by
    have hJ2 : J2 = J.ideal V := rfl
    change IsIso ((Proj.toSpecCoeff (R := B) (grade J2)) ∣_ (incV ⁻¹ᵁ O))
    rw [hJ2]
    exact BiranII.OriginalSecondOwnAffineReesOffCenterIso.RigidLiteral.literal_fixed_affine_rees_off_center_isIso
      X' J V O hOff
  have hbX : projV ≫ incV = bX := rfl
  have hbV : bV ≫ V.val.ι = bX := Category.assoc projV hAff.isoSpec.inv V.val.ι
  exact rigid_own_off_center_cartesian incV projV V.val O hV hRange hIso bX bV hbX hbV

end
end BiranII.OriginalSecondOwnAffineOffCenterCartesian
