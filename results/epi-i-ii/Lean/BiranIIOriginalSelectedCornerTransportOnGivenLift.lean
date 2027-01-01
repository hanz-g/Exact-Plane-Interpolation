import BiranIIOriginalFirstPhysicalSelectedVerticalLiftUnique
import BiranIIOriginalFirstPlaneCoordinateWitness
import BiranIINativeCentralCornerFromSelectedVerticalJets
import BiranIINativeCanonicalGammaJetComparison
import BiranIINativeSelectedMarkedDirectionCorner

/-! The entire actual D result on the originally selected vertical lift.
The input is precisely D's already-proved selected-fibre residual, including
all integral/off fields, same native cartesian plane coordinates, true
derived Gamma, and the original P0 and HOld numerical corner. The only
operation is transport through the unique native lift of the original cut;
no local geometry, rank or corner calculation is repeated. -/
namespace BiranII.OriginalSelectedCornerTransportOnGivenLift
open BiranII.OriginalFirstPhysicalZeroVerticalCartesian
open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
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


open BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalPrincipalRatioGraph BiranII.OriginalCommonPrincipalParameterZero
open BiranII.OriginalPointedCoordinateGraph

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

open BiranII.OriginalFirstPhysicalVerticalLabel
open BiranII BiranII.NativeCentralMultiSeam BiranII.NativeCanonicalGammaJetComparison
open BiranII.NativeCentralCornerFromSelectedVerticalJets
open BiranII.OriginalFirstPlaneCoordinateWitness BiranII.OriginalSurfaceAffineLabel
open BiranII.NativeSelectedMarkedDirectionCorner
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open Module LinearMap
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff (v := v i) (p := p i)
  (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

universe w'
theorem actual_original_selected_corner_transport_on_given_lift
    [Fintype ι] [DecidableEq ι]
    (coords0 : ∀ i : ι, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer0 : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coords0 i (MvPolynomial.X a)))
    {G Zk : Scheme.{u}} [Zk.Over (Spec (CommRingCat.of k))]
    (JG : ι → G.IdealSheafData) (JH : G.IdealSheafData) (Ltrue : G.Modules)
    (Isel : Zk.IdealSheafData) (Jsel : ι → Zk.IdealSheafData) (Mcentral : Zk.Modules)
    {Marks : ι → Type w'} (FOwn : ∀ i, Finset (Marks i))
    (coords : ∀ i, Marks i → k × k) (hWeight : ∀ i, Marks i → ℕ)
    (nV : ι → ℕ) (P₀ : ∀ i, Marks i → k × k) (HOld : Finset ι → ℤ)
    (t : R) (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] :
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
    let fBase : F ⟶ Spec K := pullback.snd pE sZero
    let z₀ := parameterZero (k := k)
    let uY := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
    let m₀ := pullback.fst Pu z₀
    let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
    let Jv (i : ι) : X'.IdealSheafData := ((pullback.fst uY (p i) ≫ m₀).ker).comap c
    let Vbase (i : ι) : Scheme.{u} := (Jv i).subscheme
    let eV (i : ι) : Vbase i ⟶ X' := (Jv i).subschemeι
    ∀ (JcenterSel : X'.IdealSheafData) (α : K ⟶ CommRingCat.of k)
      (vE : ∀ i, Vbase i ⟶ F) (_hvE : ∀ i, vE i ≫ fCut = eV i)
      (bV : ∀ i, (JG i).subscheme ⟶ Vbase i),
      let Ei (i : ι) : Scheme.{u} := pullback uY (p i)
      let PP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
      let PPlane : Scheme.{u} := Proj PP
      let Payload (z : ∀ i, Vbase i ⟶ F) : Prop :=
        let fE (i : ι) : Vbase i ⟶ Spec K := z i ≫ fBase
        let Bsel (i : ι) : Scheme.{u} := pullback (bV i ≫ fE i) (Spec.map α)
        let gB (i : ι) : Bsel i ⟶ (JG i).subscheme :=
          pullback.fst (bV i ≫ fE i) (Spec.map α)
        let rB (i : ι) := pullback.snd (bV i ≫ fE i) (Spec.map α)
        let Mlocal (i : ι) : (Bsel i).Modules := (Scheme.Modules.pullback (gB i)).obj
          ((Scheme.Modules.pullback (JG i).subschemeι).obj Ltrue)
        let Esel (i : ι) : Scheme.{u} := pullback (fE i) (Spec.map α)
        let eSel (i : ι) : Esel i ⟶ Vbase i := pullback.fst (fE i) (Spec.map α)
        let Hsel (i : ι) : (Bsel i).IdealSheafData := (JH.comap (JG i).subschemeι).comap (gB i)
        (∀ i, IsIntegral (Esel i) ∧
          (((JcenterSel.comap (eV i)).comap (eSel i)).support.compl : Set ↥(Esel i)).Nonempty ∧
          IsIntegral (Bsel i)) ∧
        ∃ (bSel : ∀ i, Bsel i ⟶ Esel i) (lE : ∀ i, Vbase i ⟶ Ei i)
          (eP : ∀ i, Ei i ≅ PPlane),
          (∀ i, IsPullback (gB i) (bSel i) (bV i) (eSel i) ∧
            OriginalFirstPlaneCoordinates
              (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
              (hI := hI) (avoid := avoid) (owns := owns) i (coords0 i) (hKer0 i) (eP i)) ∧
          let w (i : ι) := (eSel i ≫ lE i) ≫ (eP i).hom
          let β (i : ι) := nativeActualSelectedBetaDimension k (rB i) (bSel i) (w i) (Hsel i) (nV i)
          (∀ i, NativeCanonicalGammaJetComparison k (rB i) (Mlocal i) (FOwn i) (coords i) (hWeight i) (nV i)) ∧
          let γ (i : ι) :=
            let _ : (Bsel i).Over (Spec (CommRingCat.of k)) := ⟨rB i⟩
            finrank k (Cohomology (Mlocal i) 1)
          let cTrue (i : ι) : ℤ := (BiranII.jetLength (fun a : FOwn i => hWeight i a.val) : ℤ) -
            BiranII.tri (nV i) + β i - γ i
          (∀ i, finrank k (ker (nativeCentralVerticalMap k Isel Jsel Mcentral i)) = β i ∧
            β i = finrank k (ker (atSites (fun a : FOwn i => hWeight i a.val)
              (fun a : FOwn i => P₀ i a.val) (nV i))) ∧
            γ i = finrank k (Targets k (fun a : FOwn i => hWeight i a.val) ⧸
              range (atSites (fun a : FOwn i => hWeight i a.val)
                (fun a : FOwn i => P₀ i a.val) (nV i+1))) ∧
            (codim (range (selectedMovedTrace FOwn hWeight P₀ nV i)) : ℤ) = cTrue i) ∧
          bestCorner HOld cTrue Finset.univ ∅
            ((finrank k Γ(Mcentral,⊤) : ℤ) - ∑ i, (β i : ℤ))
      (∃ vE' : ∀ i, Vbase i ⟶ F, (∀ i, vE' i ≫ fCut = eV i) ∧ Payload vE') →
        Payload vE := by
  intro S X₀ pX X' pE C uE J K j sZero F fCut fBase z₀ uY m₀ c Jv Vbase eV
    JcenterSel α vE hvE bV Ei PP PPlane Payload hD
  obtain ⟨vE',hvE',hChosen⟩ := hD
  have hLift : vE' = vE :=
    (BiranII.OriginalFirstPhysicalSelectedVerticalLiftUnique.actual_original_first_physical_selected_vertical_lift_unique
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E α vE vE' hvE hvE').1
  exact Eq.mp (congrArg Payload hLift) hChosen

end
end BiranII.OriginalSelectedCornerTransportOnGivenLift
