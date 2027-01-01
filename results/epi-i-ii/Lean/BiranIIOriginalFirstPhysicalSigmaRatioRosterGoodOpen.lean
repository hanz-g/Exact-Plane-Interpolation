import BiranIIOriginalFirstPhysicalSigmaRosterGoodOpen

/-! The same actual registered marked sections are separated at the literal selected residue by arbitrary ring ratios having the prescribed distinct residue directions. Principal good-open choice then follows from the unchanged exact closed section roster. -/
namespace BiranII.OriginalFirstPhysicalSigmaRatioRosterGoodOpen
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstReesGraphTauLift reesAlgebra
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

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))
local notation "jb" i:arg => (originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

open BiranII.OriginalFirstGluedGraphArrow
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "Lf" => (originalFirstGluedGraphArrow (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "sec" => (originalGluedRelativeGraphSection (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "zPar" => (parameterZero (k := k))
local notation "Zzero" => (pullback Pu zPar)

open BiranII.OriginalGluedSelectedZeroFiberMark BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalRosterSurfaceReadback
open BiranII.OriginalFirstRelativeSelectedRatioDiscrimination
open BiranII.OriginalFirstGluedRelativeSectionClosed
open BiranII.OriginalFirstTypedMarkedRelativeSection BiranII.OriginalFirstTypedMarkedRelativeGraphComparison
local notation "label" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))
local notation "apar" i:arg => (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k (A i)))))


local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

open BiranII.OriginalFirstPhysicalSigmaRoster BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen BiranII.ClosedSectionRosterGoodOpen

theorem actual_original_first_physical_sigma_ratio_roster_selected_pairwise (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r) (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar)
    (axis : ∀ i, Fin 2 → Polynomial (A i))
    (haxisMem : ∀ i a, axis i a ∈ Jb i)
    (dir : ∀ i, Marks i → Fin 2 → k)
    (hdir : ∀ i, Pairwise (fun a b : Marks i => dir i a ≠ dir i b))
    (ratio : ∀ i, Marks i → Fin 2 → R)
    (hResidue : ∀ i j a, r (ratio i j a) = dir i j a)
    (haxes : ∀ i j a, (M i j).graph (axis i a) =
      (M i j).graph Polynomial.X * ratio i j a) :
    let s₀ : ↥(Spec (CommRingCat.of R)) :=
      Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k)
    Pairwise (fun a b : Σ i, Marks i => (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M) a s₀ ≠ (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M) b s₀) := by
  classical
  let K : Scheme.{u} := Spec (CommRingCat.of k)
  let S : Scheme.{u} := Spec (CommRingCat.of R)
  let E : Scheme.{u} := pullback Pu (mu t)
  let z : ↥K := (⊥ : PrimeSpectrum k)
  let a : K ⟶ S := Spec.map (CommRingCat.ofHom r)
  let down : E ⟶ Y := pullback.fst Pu (mu t) ≫
    (proj ≫ pullback.fst π (originalParameterProjection k))
  let m (i : ι) (j : Marks i) : S ⟶ E := originalFirstPhysicalRosterEntryRelative (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i t r (M i j)
  have hlabel₀ (i : ι) (j : Marks i) : down (m i j (a z)) = p i z :=
    (congrArg (fun y : ↥E => down y) (Scheme.Hom.comp_apply a (m i j) z)).symm.trans
      ((Scheme.Hom.comp_apply (a ≫ m i j) down z).symm.trans
        (congrArg (fun h : K ⟶ Y => h z)
          (actual_original_first_physical_roster_relative_selected_label (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
            i t r (M i j) h0)))
  change Pairwise (fun x y : Σ i, Marks i => m x.1 x.2 (a z) ≠ m y.1 y.2 (a z))
  intro x y hxy
  rcases x with ⟨i, j⟩
  rcases y with ⟨l, j'⟩
  by_cases hcross : i = l
  · subst l
    have hj : j ≠ j' := fun H => hxy (congrArg (fun c : Marks i => (⟨i, c⟩ : Σ l, Marks l)) H)
    have hf : dir i j ≠ dir i j' := hdir i hj
    obtain ⟨c, hc⟩ : ∃ c : Fin 2, dir i j c ≠ dir i j' c := by
      by_contra H
      apply hf
      funext c
      by_contra Hc
      exact H ⟨c, Hc⟩
    let Q₀ : R := ratio i j c
    let Q₁ : R := ratio i j' c
    have hq : r Q₀ ≠ r Q₁ := fun H =>
      hc ((hResidue i j c).symm.trans (H.trans (hResidue i j' c)))
    let hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i :=
      actual_first_center_chart_tau_mem (v := v i) (π := π) (hv := hv i) (I := I)
        (p := p) (hbase := hbase) (i := i) (avoid := avoid i) (hI := hI) (hp := owns i)
    exact actual_original_relative_same_chart_selected_points_ne (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i hx (M i j).graph (M i j').graph (M i j).centerImage (M i j').centerImage
      (M i j).regular (M i j').regular t (M i j).parameter (M i j').parameter
      (M i j).scalars (M i j').scalars r (M i j).labelReadback (M i j').labelReadback
      (axis i c) (haxisMem i c) Q₀ Q₁ (haxes i j c) (haxes i j' c) hq
  · intro hh
    have hp : p i z = p l z := (hlabel₀ i j).symm.trans
      ((congrArg (fun w : ↥E => down w) hh).trans (hlabel₀ l j'))
    have hv₀ : p i z ∈ Set.range (v i) := owns i ⟨z, rfl⟩
    have hp₁ : p i z ∈ Set.range (p l) := ⟨z, hp.symm⟩
    exact Set.disjoint_left.mp (avoid i l (Ne.symm hcross)) hv₀ hp₁


variable [Finite (Σ i, Marks i)]

theorem exists_original_first_physical_sigma_ratio_roster_principal_good_open [IsSeparated π] (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar)
    (axis : ∀ i, Fin 2 → Polynomial (A i))
    (haxisMem : ∀ i a, axis i a ∈ Jb i)
    (dir : ∀ i, Marks i → Fin 2 → k)
    (hdir : ∀ i, Pairwise (fun a b : Marks i => dir i a ≠ dir i b))
    (ratio : ∀ i, Marks i → Fin 2 → R)
    (hResidue : ∀ i j a, r (ratio i j a) = dir i j a)
    (haxes : ∀ i j a, (M i j).graph (axis i a) =
      (M i j).graph Polynomial.X * ratio i j a) :
    let S : Scheme.{u} := Spec (CommRingCat.of R)
    let s₀ : ↥S := Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k)
    ∃ d : Γ(S, ⊤), s₀ ∈ S.basicOpen d ∧
      S.basicOpen d ≤ originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M h0 := by
  let S : Scheme.{u} := Spec (CommRingCat.of R)
  let T : Scheme.{u} := pullback Pu (mu t)
  let f : T ⟶ S := pullback.snd Pu (mu t)
  let r₀ : ↥S := Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k)
  let m : (Σ i, Marks i) → (S ⟶ T) := originalFirstPhysicalSigmaRosterRelative (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M
  have hclosed (b : Σ i, Marks i) : IsClosedImmersion (m b) :=
    (actual_original_first_physical_roster_entry_closed (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      b.1 t r (M b.1 b.2) h0).1
  have hsec (b : Σ i, Marks i) : m b ≫ f = 𝟙 S := pullback.lift_snd _ _ _
  have hpair : Pairwise (fun a b : Σ i, Marks i => m a r₀ ≠ m b r₀) :=
    actual_original_first_physical_sigma_ratio_roster_selected_pairwise (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      t r M h0 axis haxisMem dir hdir ratio hResidue haxes
  let _ : IsAffine S := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  exact exists_principal_closedSectionRosterGoodOpen m hclosed f hsec r₀ hpair

end
end BiranII.OriginalFirstPhysicalSigmaRatioRosterGoodOpen
