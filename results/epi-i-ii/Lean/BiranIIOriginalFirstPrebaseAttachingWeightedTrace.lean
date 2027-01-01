import BiranIIOriginalFirstPrebaseAttachingD0Tensor
import BiranIIOriginalFirstGlobalWeightedModuleOnChart

/-! On the same original prebase attaching line, the full original first weighted exceptional ideal as a module contributes exactly the correct positive twist, alongside the actual D₀ fibre. This is the literal weighted vertical factor, not merely an abstract native O(n) surrogate. -/
namespace BiranII.OriginalFirstPrebaseAttachingWeightedTrace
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
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)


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

theorem actual_original_first_prebase_attaching_D0_weighted_vertical_trace
    (D₀ : Y.Modules) (s : Finset ι) (weight : ι → ℕ)
    (hProper : IsProper Pu) (i : ι) (hi : i ∈ s)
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
      BiranII.OriginalFirstPrebaseThreeChartCover.actual_original_first_prebase_three_generators (π := π) (p := p) (hbase := hbase)
        (i := i) (v := v i) (hv := hv i) (I := I)
        (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
    let hx : ∀ a, x a ∈ Jb i := fun a => hJ ▸ Ideal.subset_span ⟨a, rfl⟩
    let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let PPlane : Scheme.{u} := Proj GP
    let PLine : Scheme.{u} := Proj (MvPolynomial.homogeneousSubmodule
      {a : Option (Fin 2) // a ≠ none} k)
    let g : Proj (Gri i) ⟶ PPlane :=
      nativeReesProjectiveCoordinates (algebraMap k S) (Jb i) x hx hJ
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let Jreal := ((U.ι ≫ m₀).ker).comap (emb i)
    let j : PLine ⟶ PPlane := projectiveLabelledHyperplane (k := k) (none : Option (Fin 2))
    let Jstr : (Zb).IdealSheafData := (U.ι ≫ m₀).ker
    let Jw : (Zb).IdealSheafData := ∏ b ∈ s, ((mark b).ker.comap proj) ^ weight b
    let toY : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
    let base : Jreal.subscheme ⟶ Spec (CommRingCat.of k) :=
      Jreal.subschemeι ≫ pullback.snd uY (p i)
    ∃ r : Jreal.subscheme ⟶ Jstr.subscheme,
      IsPullback Jreal.subschemeι r (emb i) Jstr.subschemeι ∧
      r ≫ (Jstr.subschemeι ≫ toY) = base ≫ p i ∧
      ∃ b : pullback uY (p i) ⟶ Proj (Gri i), b ≫ leg i = emb i ∧
        ∃ e : pullback uY (p i) ≅ PPlane, e.hom = b ≫ g ∧
          e.hom ≫ Proj.toSpecCoeff (R := k) GP = pullback.snd uY (p i) ∧
          ∃ eR : Jreal.subscheme ≅ PLine,
            IsPullback Jreal.subschemeι eR.hom e.hom j ∧
            let A₀ := (Scheme.Modules.pullback r).obj
              ((Scheme.Modules.pullback (Jstr.subschemeι ≫ toY)).obj D₀)
            let B₀ := (Scheme.Modules.pullback base).obj
              ((Scheme.Modules.pullback (p i)).obj D₀)
            let A₁ := (Scheme.Modules.pullback (Jreal.subschemeι ≫ emb i)).obj Jw.sheaf
            let B₁ := (Scheme.Modules.pullback eR.hom).obj
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule
                {a : Option (Fin 2) // a ≠ none} k) (n : ℤ))
            Nonempty (A₀ ≅ B₀) ∧ Nonempty (A₁ ≅ B₁) ∧
              Nonempty (TauCeti.SheafOfModules.tensorProduct Jreal.subscheme.sheaf A₀ A₁ ≅
              TauCeti.SheafOfModules.tensorProduct Jreal.subscheme.sheaf B₀ B₁) := by
  intro n P S F x hJ hx GP PPlane PLine g U Jreal j Jstr Jw toY base
  obtain ⟨r,Hr,hr,⟨eD⟩⟩ := actual_original_first_prebase_attaching_D0_fibre
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i D₀
  obtain ⟨b,hb,e,he,eg,eR,H,⟨eT⟩⟩ := actual_original_first_prebase_attaching_twist
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) n hProper i coord hKer hEtale
  obtain ⟨eW⟩ := actual_first_original_weighted_module_on_marked_rees
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) s weight i hi x hx hJ
  let a : Jreal.subscheme ⟶ Proj (Gri i) := Jreal.subschemeι ≫ b
  let l : Proj (Gri i) ⟶ Zb := leg i
  have hArrow : a ≫ l = Jreal.subschemeι ≫ emb i :=
    (Category.assoc Jreal.subschemeι b l).trans (congrArg (Jreal.subschemeι ≫ ·) hb)
  refine ⟨r,Hr,hr,b,hb,e,he,eg,eR,H,?_⟩
  intro A₀ B₀ A₁ B₁
  let e₀ : A₀ ≅ B₀ := eD
  let e₁ : A₁ ≅ B₁ :=
    (Scheme.Modules.pullbackCongr hArrow.symm).app Jw.sheaf ≪≫
      ((Scheme.Modules.pullbackComp a l).app Jw.sheaf).symm ≪≫
      (Scheme.Modules.pullback a).mapIso eW ≪≫ eT
  exact ⟨⟨e₀⟩,⟨e₁⟩,⟨TauCeti.SheafOfModules.tensorProductCongrLeft Jreal.subscheme.sheaf (N := A₁) e₀ ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight Jreal.subscheme.sheaf (M := B₀) e₁⟩⟩

end
end BiranII.OriginalFirstPrebaseAttachingWeightedTrace
