import BiranIIOriginalFirstPhysicalSelectedVerticalLiftUnique
import BiranIINativeCanonicalGammaJetComparison
import BiranIINativeCentralMultiSeam

/-! At fixed residue α, transport the derived Γ comparison to the unique lift vE on the same
vertical cut. Keep the selected pullback, central restriction map and marked jet costs. -/
namespace BiranII.OriginalSelectedCornerNumbersOnSameVerticalLift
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
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open Module LinearMap
open scoped BigOperators

universe z w'
theorem actual_original_selected_corner_numbers_on_same_vertical_lift
    [Fintype ι] [DecidableEq ι]
    {G Zk : Scheme.{u}} [Zk.Over (Spec (CommRingCat.of k))]
    (JG : ι → G.IdealSheafData) (Ltrue : G.Modules)
    (Isel : Zk.IdealSheafData) (Jsel : ι → Zk.IdealSheafData) (Mcentral : Zk.Modules)
    {Marks : ι → Type w'} (FOwn : ∀ i, Finset (Marks i))
    (coords : ∀ i, Marks i → k × k) (hWeight : ∀ i, Marks i → ℕ)
    (nV : ι → ℕ)
    {V : Type z} [AddCommGroup V] [Module k V]
    (rFixed : ∀ i, V →ₗ[k] Layer k (nV i)) (c₀ β : ι → ℕ)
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
    ∀ (α : K ⟶ CommRingCat.of k) (vE vE' : ∀ i, Vbase i ⟶ F)
      (_hvE : ∀ i, vE i ≫ fCut = eV i)
      (_hvE' : ∀ i, vE' i ≫ fCut = eV i)
      (bV : ∀ i, (JG i).subscheme ⟶ Vbase i),
      let fE (z : ∀ i, Vbase i ⟶ F) (i : ι) : Vbase i ⟶ Spec K := z i ≫ fBase
      let Bsel (z : ∀ i, Vbase i ⟶ F) (i : ι) : Scheme.{u} :=
        pullback (bV i ≫ fE z i) (Spec.map α)
      let gB (z : ∀ i, Vbase i ⟶ F) (i : ι) : Bsel z i ⟶ (JG i).subscheme :=
        pullback.fst (bV i ≫ fE z i) (Spec.map α)
      let rB (z : ∀ i, Vbase i ⟶ F) (i : ι) : Bsel z i ⟶ Spec (CommRingCat.of k) :=
        pullback.snd (bV i ≫ fE z i) (Spec.map α)
      let Mlocal (z : ∀ i, Vbase i ⟶ F) (i : ι) : (Bsel z i).Modules :=
        (Scheme.Modules.pullback (gB z i)).obj
          ((Scheme.Modules.pullback (JG i).subschemeι).obj Ltrue)
      let γ (z : ∀ i, Vbase i ⟶ F) (i : ι) : ℕ :=
        let _ : (Bsel z i).Over (Spec (CommRingCat.of k)) := ⟨rB z i⟩
        finrank k (Cohomology (Mlocal z i) 1)
      let cTrue (z : ∀ i, Vbase i ⟶ F) (i : ι) : ℤ :=
        (BiranII.jetLength (fun a : FOwn i => hWeight i a.val) : ℤ) -
          BiranII.tri (nV i) + β i - γ z i
      let βJet (i : ι) : ℕ := finrank k (ker (atSites
        (fun a : FOwn i => hWeight i a.val) (fun a : FOwn i => coords i a.val) (nV i)))
      let γJet (i : ι) : ℕ := finrank k (Targets k (fun a : FOwn i => hWeight i a.val) ⧸
        range (atSites (fun a : FOwn i => hWeight i a.val)
          (fun a : FOwn i => coords i a.val) (nV i+1)))
      (∀ i, NativeCanonicalGammaJetComparison k (rB vE' i) (Mlocal vE' i)
        (FOwn i) (coords i) (hWeight i) (nV i)) →
      (∀ i, finrank k (ker (nativeCentralVerticalMap k Isel Jsel Mcentral i)) = β i ∧
        (c₀ i : ℤ) = cTrue vE' i ∧ β i = βJet i ∧ γ vE' i = γJet i) →
      bestCorner (outerCount rFixed) (cTrue vE') Finset.univ ∅
        ((finrank k Γ(Mcentral,⊤) : ℤ) - ∑ i, (β i : ℤ)) →
      (∀ i, NativeCanonicalGammaJetComparison k (rB vE i) (Mlocal vE i)
        (FOwn i) (coords i) (hWeight i) (nV i)) ∧
      (∀ i, finrank k (ker (nativeCentralVerticalMap k Isel Jsel Mcentral i)) = βJet i ∧
        γ vE i = γJet i) ∧
      bestCorner (outerCount rFixed) (fun i : ι => (c₀ i : ℤ)) Finset.univ ∅
        ((finrank k Γ(Mcentral,⊤) : ℤ) - ∑ i, (βJet i : ℤ)) := by
  intro S X₀ pX X' pE C uE J K j sZero F fCut fBase z₀ uY m₀ c Jv Vbase eV
    α vE vE' hvE hvE' bV fE Bsel gB rB Mlocal γ cTrue βJet γJet hGamma hLocal hCorner
  have hLift : vE' = vE :=
    (BiranII.OriginalFirstPhysicalSelectedVerticalLiftUnique.actual_original_first_physical_selected_vertical_lift_unique
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E α vE vE' hvE hvE').1
  have hG : (∀ i, NativeCanonicalGammaJetComparison k (rB vE' i) (Mlocal vE' i)
        (FOwn i) (coords i) (hWeight i) (nV i)) =
      (∀ i, NativeCanonicalGammaJetComparison k (rB vE i) (Mlocal vE i)
        (FOwn i) (coords i) (hWeight i) (nV i)) :=
    congrArg (fun z : ∀ i, Vbase i ⟶ F =>
      ∀ i, NativeCanonicalGammaJetComparison k (rB z i) (Mlocal z i)
        (FOwn i) (coords i) (hWeight i) (nV i)) hLift
  have hγ : γ vE' = γ vE := congrArg γ hLift
  refine ⟨Eq.mp hG hGamma,?_,?_⟩
  · intro i
    exact ⟨(hLocal i).1.trans (hLocal i).2.2.1,
      (congrFun hγ i).symm.trans (hLocal i).2.2.2⟩
  · have hCost : (fun i : ι => (c₀ i : ℤ)) = cTrue vE' :=
      funext (fun i => (hLocal i).2.1)
    have hSum : (∑ i, (β i : ℤ)) = ∑ i, (βJet i : ℤ) :=
      Finset.sum_congr rfl (fun i _ =>
        congrArg (fun a : ℕ => (a : ℤ)) (hLocal i).2.2.1)
    rw [hCost,← hSum]
    exact hCorner

end
end BiranII.OriginalSelectedCornerNumbersOnSameVerticalLift
