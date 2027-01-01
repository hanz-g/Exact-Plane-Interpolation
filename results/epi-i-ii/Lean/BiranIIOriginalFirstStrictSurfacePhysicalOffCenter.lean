import BiranIIOriginalSecondCenterAvoidsStrictSurface
import BiranIIOriginalSecondCenterPhysicalParameterZeroIdeal

namespace BiranII.OriginalFirstStrictSurfacePhysicalOffCenter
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





open BiranII.OriginalCommonPrincipalParameterZero BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalPointedCoordinateGraph

open BiranII.OriginalSecondCenterPhysicalParameterZeroMarks
open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.SecondCenterDisjointIdealBaseChange

local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))


open BiranII.OriginalSecondCenterAvoidsStrictSurface
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstPrebaseSurfaceZeroSection
open BiranII.OriginalAbsoluteFirstCenterCover

local notation "z₀" => (BiranII.OriginalPointedCoordinateGraph.parameterZero (k := k))
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

/-- The cut of the same original strict surface factors through the
complement of the actual cut second-center support. It is an arrow
over the exact physical F, not a replacement with a model component. -/
theorem actual_original_first_strict_surface_factors_off_second_cut_center
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (hProper : IsProper Pu) (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = z₀)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] :
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ physicalSecondReesBase R := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
    let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
    let J : Ideal C := Ideal.span ({uE t} : Set C)
    let K : CommRingCat.{u} := CommRingCat.of (C ⧸ J)
    let jC : C ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk J)
    let sZero : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
    let F : Scheme.{u} := pullback pE sZero
    let fCut : F ⟶ X' := pullback.fst pE sZero
    let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let Istr := (((U.ι ≫ pullback.fst Pu z₀).ker).comap c).comap fCut
    let J₀ := (Jcenter t r M E).comap fCut
    let off₀ : F.Opens := ⟨(J₀.support : Set ↥F)ᶜ, J₀.support.isClosed.isOpen_compl⟩
    ∃ j : Istr.subscheme ⟶ off₀.toScheme, j ≫ off₀.ι = Istr.subschemeι := by
  intro X₀ pX X' pE C uE J K jC sZero F fCut c U Istr J₀ off₀
  let IstrE : X'.IdealSheafData := ((U.ι ≫ pullback.fst Pu z₀).ker).comap c
  have hd : Disjoint (IstrE.support : Set ↥X') ((Jcenter t r M E).support : Set ↥X') :=
    actual_original_second_center_support_disjoint_first_strict_surface
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E
  have hf : Disjoint (Istr.support : Set ↥F) (J₀.support : Set ↥F) := by
    change Disjoint ((IstrE.comap fCut).support : Set ↥F)
      (((Jcenter t r M E).comap fCut).support : Set ↥F)
    rw [Scheme.IdealSheafData.support_comap IstrE fCut,
      Scheme.IdealSheafData.support_comap (Jcenter t r M E) fCut]
    exact Disjoint.preimage fCut hd
  have hRange : Set.range Istr.subschemeι ⊆ Set.range off₀.ι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Opens.range_ι]
    intro y hy
    exact fun h => (Set.disjoint_left.mp hf) hy h
  exact ⟨IsOpenImmersion.lift off₀.ι Istr.subschemeι hRange,
    IsOpenImmersion.lift_fac _ _ hRange⟩

end
end BiranII.OriginalFirstStrictSurfacePhysicalOffCenter
