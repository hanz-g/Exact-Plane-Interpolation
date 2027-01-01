import BiranIIOriginalCommonPrincipalParameterZero
import BiranIIOriginalFirstPhysicalSigmaGoodOpenMarks
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The actual same original marks in the original first family after the
canonical closed-parameter cut. No new chosen residual point or roster. -/
namespace BiranII.OriginalSecondCenterPhysicalParameterZeroMarks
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




open BiranII.OriginalCommonPrincipalParameterZero BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalPointedCoordinateGraph

theorem actual_original_second_center_same_marks_over_parameter_zero
    [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (_h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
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
    let g : CommRingCat.of k ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
        ((Ideal.Quotient.mk J).comp (uE.comp (algebraMap k R)))
    let sZero : Spec K ⟶ E.toScheme := Spec.map j ≫ E.toScheme.isoSpec.inv
    let sK : Spec K ⟶ Spec (CommRingCat.of k) := Spec.map g
    let F : Scheme.{u} := pullback pE sZero
    let fCut : F ⟶ X' := pullback.fst pE sZero
    let fE : F ⟶ Spec K := pullback.snd pE sZero
    IsPullback fCut (fE ≫ sK) (pE ≫ E.ι ≫ mu t) (parameterZero (k := k)) ∧
      ∀ a : Σ i, Marks i,
        let mE : E.toScheme ⟶ X' := q t r M E a
        ∃ mZero : Spec K ⟶ F,
          IsPullback mZero sZero fCut mE ∧
          mZero ≫ fE = 𝟙 (Spec K) ∧
          IsClosedImmersion mZero ∧
          mZero.ker = mE.ker.comap fCut := by
  intro S X₀ pX X' pE C uE J K j g sZero sK F fCut fE
  have hBase : IsPullback sZero sK (E.ι ≫ mu t) (parameterZero (k := k)) :=
    actual_original_common_principal_parameter_zero_cartesian (k := k) t E
  have hF : IsPullback fE fCut sZero pE := (IsPullback.of_hasPullback pE sZero).flip
  refine ⟨(hF.paste_horiz hBase.flip).flip, ?_⟩
  intro a mE
  have hSection : mE ≫ pE = 𝟙 E.toScheme :=
    (actual_original_first_physical_sigma_open_mark_projections
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M E a).2
  have hRect : IsPullback (𝟙 (Spec K)) sZero sZero (mE ≫ pE) := by
    rw [hSection]
    exact IsPullback.of_id_fst
  let mZero : Spec K ⟶ F := hF.lift (𝟙 (Spec K)) (sZero ≫ mE)
    (hRect.w.trans (Category.assoc sZero mE pE).symm)
  have hM : IsPullback mZero sZero fCut mE := hRect.of_right' hF
  have hOver : mZero ≫ fE = 𝟙 (Spec K) := hF.lift_fst _ _ _
  let _ : IsClosedImmersion mE :=
    actual_original_first_physical_sigma_open_mark_closed
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M _h0 E a
  have hClosed : IsClosedImmersion mZero :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hM.flip inferInstance
  have hKernel : mZero.ker = mE.ker.comap fCut := by
    let e := hM.isoPullback
    have hMap : e.hom ≫ pullback.fst fCut mE = mZero := hM.isoPullback_hom_fst
    calc
      mZero.ker = (e.hom ≫ pullback.fst fCut mE).ker :=
        congrArg (fun a' : Spec K ⟶ F => a'.ker) hMap.symm
      _ = (pullback.fst fCut mE).ker := Scheme.Hom.ker_comp_of_isIso e.hom _
      _ = mE.ker.comap fCut := Scheme.IdealSheafData.ker_fst_of_isClosedImmersion mE fCut
  exact ⟨mZero, hM, hOver, hClosed, hKernel⟩

end
end BiranII.OriginalSecondCenterPhysicalParameterZeroMarks
