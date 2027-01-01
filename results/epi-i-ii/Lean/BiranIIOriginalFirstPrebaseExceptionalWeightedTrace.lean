import BiranIIOriginalFirstPrebaseAttachingWeightedTrace

/-! Entire original E_i, before the attaching line: original D0 fibre and the full
global vertical weighted module via the same original exceptional projective map. -/
namespace BiranII.OriginalFirstPrebaseExceptionalWeightedTrace
open BiranII.OriginalFirstPrebaseAttachingD0
open BiranII.OriginalFirstGlobalWeightedModuleOnChart
open BiranII.OriginalFirstPrebaseAttachingTwist
open BiranII.OriginalFirstPrebaseAttachingTwist BiranII.OriginalFirstPrebaseAttachingD0
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstPrebaseAttachingProjectiveLine BiranII.OriginalAttachingNativeTwistingIso
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))
local notation "Gri" i:arg => (grade (Jb i))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstStandardReesZeroFibre
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter

open BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.OriginalFirstPrebaseExceptionalFibreNativeOpen

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)
local notation "mark" i:arg => (originalSurfaceZeroRosterMark
  (π := π) (p := p) (hbase := hbase) i)

open BiranII.OriginalFirstPrebaseExceptionalOwnMarkedRees
open BiranII.NativeReesHomogeneousCoordinates
attribute [local instance] MvPolynomial.gradedAlgebra



open BiranII.OriginalFirstPrebaseNativeExceptionalFullIdeal
open BiranII.NativeReesProjectiveAwayReadback
open HomogeneousLocalization


open BiranII.OriginalFirstPrebaseExceptionalProjectiveChartSquare
open BiranII.OriginalFirstPrebaseStrictSurfaceOnNativeAxis
open BiranII.OriginalFirstPrebaseSelectedAxisMembership
open BiranII.OriginalFirstNativeReesOverlapRatios
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.ProjectiveLabelledHyperplaneAway
open BiranII.ProjectiveLabelledHyperplaneAwayKernel BiranII.ProjectiveLabelledHyperplaneIdeal


open BiranII.OriginalFirstPrebaseAttachingHyperplaneOnAxis BiranII.OriginalFirstPrebaseAttachingHyperplaneOnTau
open BiranII.OriginalFirstPrebaseExceptionalThreeChartCover
open BiranII.FiniteIdealSheafOpenCover


open BiranII.OriginalFirstPrebaseAttachingHyperplaneIdeal
open BiranII.OriginalFirstPrebaseExceptionalProjectiveIso
open BiranII.OriginalFirstPrebaseExceptionalProjectiveOverGround
open BiranII.ProjectiveLabelledHyperplaneClosed

open BiranII.OriginalAttachingNativeTwistingIso

theorem actual_original_first_prebase_exceptional_D0_weighted_vertical_trace
    (D₀ : Y.Modules) (s : Finset ι) (weight : ι → ℕ) (i : ι) (hi : i ∈ s)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) :
    let n := weight i
    let P := MvPolynomial (Option (Fin 2)) k
    let S := Polynomial (A i)
    let F : P →+* S := originalFirstPrebaseCoordinateCoeff coord
    let x : Option (Fin 2) → S := fun j => F (MvPolynomial.X j)
    let hJ : Ideal.span (Set.range x) = Jb i :=
      BiranII.OriginalFirstPrebaseThreeChartCover.actual_original_first_prebase_three_generators
        (π := π) (p := p) (hbase := hbase)
        (i := i) (v := v i) (hv := hv i) (I := I)
        (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
    let hx : ∀ a, x a ∈ Jb i := fun a => hJ ▸ Ideal.subset_span ⟨a, rfl⟩
    let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let PPlane : Scheme.{u} := Proj GP
    let g : Proj (Gri i) ⟶ PPlane :=
      nativeReesProjectiveCoordinates (algebraMap k S) (Jb i) x hx hJ
    let Jw : (Zb).IdealSheafData := ∏ b ∈ s, ((mark b).ker.comap proj) ^ weight b
    let toY : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
    let base : pullback uY (p i) ⟶ Spec (CommRingCat.of k) := pullback.snd uY (p i)
    ∃ b : pullback uY (p i) ⟶ Proj (Gri i), b ≫ leg i = emb i ∧
      ∃ e : pullback uY (p i) ≅ PPlane, e.hom = b ≫ g ∧
        e.hom ≫ Proj.toSpecCoeff (R := k) GP = base ∧ (emb i) ≫ toY = base ≫ p i ∧
        let A₀ := (Scheme.Modules.pullback ((emb i) ≫ toY)).obj D₀
        let B₀ := (Scheme.Modules.pullback base).obj ((Scheme.Modules.pullback (p i)).obj D₀)
        let A₁ := (Scheme.Modules.pullback (emb i)).obj Jw.sheaf
        let B₁ := (Scheme.Modules.pullback e.hom).obj (Proj.twistingSheaf GP (n : ℤ))
        Nonempty (A₀ ≅ B₀) ∧ Nonempty (A₁ ≅ B₁) ∧
          Nonempty (TauCeti.SheafOfModules.tensorProduct (pullback uY (p i)).sheaf A₀ A₁ ≅
            TauCeti.SheafOfModules.tensorProduct (pullback uY (p i)).sheaf B₀ B₁) := by
  intro n P S F x hJ hx GP PPlane g Jw toY base
  obtain ⟨b,hb,e,he⟩ := actual_original_first_prebase_exceptional_projective_iso
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i coord hKer hEtale
  have hg : e.hom ≫ Proj.toSpecCoeff (R := k) GP = base :=
    (congrArg (fun (f : pullback uY (p i) ⟶ PPlane) =>
      f ≫ Proj.toSpecCoeff (R := k) GP) he).trans
      (actual_original_first_prebase_exceptional_projective_over_ground
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) i coord hKer b hb)
  let y := pullback.fst π (originalParameterProjection k)
  have hu : m₀ ≫ toY = uY := (Category.assoc m₀ proj y).symm.trans
    (actual_original_first_prebase_absolute_zero_to_surface_readback
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)).symm
  let f := pullback.fst uY (p i)
  have hE : (emb i) ≫ toY = base ≫ p i :=
    (Category.assoc f m₀ toY).trans
      ((congrArg (f ≫ ·) hu).trans (pullback.condition (f := uY) (g := p i)))
  obtain ⟨eW⟩ := actual_first_original_weighted_module_on_marked_rees
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) s weight i hi x hx hJ
  let eG := originalNativeReesTwistingIso (algebraMap k S) (Jb i) x hx hJ n
  refine ⟨b,hb,e,he,hg,hE,?_⟩
  intro A₀ B₀ A₁ B₁
  let e₀ : A₀ ≅ B₀ := (Scheme.Modules.pullbackCongr hE).app D₀ ≪≫
    ((Scheme.Modules.pullbackComp base (p i)).app D₀).symm
  let Tw : PPlane.Modules := Proj.twistingSheaf GP (n : ℤ)
  let e₁ : A₁ ≅ B₁ :=
    (Scheme.Modules.pullbackCongr hb.symm).app Jw.sheaf ≪≫
      ((Scheme.Modules.pullbackComp b (leg i)).app Jw.sheaf).symm ≪≫
      (Scheme.Modules.pullback b).mapIso (eW ≪≫ eG.symm) ≪≫
      (Scheme.Modules.pullbackComp b g).app Tw ≪≫
      (Scheme.Modules.pullbackCongr he.symm).app Tw
  exact ⟨⟨e₀⟩,⟨e₁⟩,⟨TauCeti.SheafOfModules.tensorProductCongrLeft (pullback uY (p i)).sheaf
    (N := A₁) e₀ ≪≫ TauCeti.SheafOfModules.tensorProductCongrRight (pullback uY (p i)).sheaf
    (M := B₀) e₁⟩⟩

end
end BiranII.OriginalFirstPrebaseExceptionalWeightedTrace
