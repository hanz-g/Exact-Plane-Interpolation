import BiranIIJointOuterDimensions
import BiranIIJointTraceAction
import BiranIIOriginalFirstPrebaseFixedGeometricOuterDirectionSelection

/-! Paper II (3.1). The restriction maps below start on sections of
    the actual strict transform. The coordinate lines, trace isomorphisms
    and Cartesian squares are part of the conclusion. A single outer
    dimension function is used throughout. -/
namespace BiranII.JointGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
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
variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalNativeTauTensorForward
open BiranII.OriginalPointedCoordinateGraph BiranII.OriginalFirstPrebaseSurfaceZeroSection
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstRelativeProperEtale EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.OriginalFirstPrebaseStrictWeightedGroundSections
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
open LinearMap Module
local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)
local notation "mark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)


local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)
open BiranII.OriginalFirstPrebaseFixedGeometricOuterDirectionSelection
open BiranII.OriginalFirstPrebaseFixedOuterRoster BiranII.OriginalFirstPlaneCoordinateWitness
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.NativeCentralFixedOuterLayerMap
open BiranII.NativeSelectedMarkedDirectionCorner AlgebraicGeometry.Scheme.Modules
open BiranII.NativeMatrixMovedMatchingMinimum BiranII.NativeProjectiveMatchingBigChart
open BiranII.NativeMatrixMovedTraceInvariants BiranII.NativeTopJetTraceDefects
open BiranII.NativeProjectiveMatrixMatching BiranII.NativeMatrixMovedJetRows
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxRecDepth 4096
universe z

def outerOnY [Fintype ι] [DecidableEq ι] (D₀ : Y.Modules) (nV : ι → ℕ) (T : Finset ι) : ℤ :=
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let J : Y.IdealSheafData := ∏ b ∈ (Finset.univ : Finset ι), (p b).ker ^
    (nV b + if b ∈ T then 1 else 0)
  (Module.finrank k Γ(siteTensor D₀ J.sheaf,⊤) : ℤ)

def projectedMinimum [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {J : ι → Type z}
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (F : ∀ i, Finset (J i)) (n : ∀ i, J i → ℕ) (P₀ : ∀ i, J i → k × k)
    (d : ι → ℕ) (r : ∀ i, V →ₗ[k] Layer k (d i)) (bnd : ℤ) : Prop :=
  let NN (i : ι) (a : F i) := n i a.val
  let PP (i : ι) (a : F i) := P₀ i a.val
  let M := matrixMovedSeamDim d NN PP r
      ∃ (x₀ : ProjectiveMotionVariable ι → k) (Δ : ProjectiveMotionRing k ι),
        MvPolynomial.eval x₀ Δ ≠ 0 ∧
        Dense (PrimeSpectrum.basicOpen Δ : Set (PrimeSpectrum (ProjectiveMotionRing k ι))) ∧
        (∀ q, bnd ≤ (M q : ℤ)) ∧
        (∀ a, bnd ≤ (fixedSeamDimension d NN PP r a : ℤ)) ∧
        (∀ x, MvPolynomial.eval x Δ ≠ 0 →
          originalMotionBigCell (normalizedMotionMatrix x) ∧
          (M (normalizedMotionMatrix x) : ℤ) = bnd ∧
          realizedProjectiveSeam d NN PP r (normalizedMotionMatrix x)
            (M (normalizedMotionMatrix x)))

def fixedOuterMinimum [IsAlgClosed k] [Fintype ι] [DecidableEq ι] [CharZero k]
    (coord : ∀ i, AxisPolynomial k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    (D₀ : Y.Modules) (weight : ι → ℕ)
    {Marks : ι → Type z} (F : ∀ i, Finset (Marks i)) (n : ∀ i, Marks i → ℕ)
    (P₀ : ∀ i, Marks i → k × k) (bnd : ℤ) : Prop :=
    let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
    let s : Finset ι := Finset.univ
    let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let PPlane : Scheme.{u} := Proj GP
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let Jstr : (Zb).IdealSheafData := (U.ι ≫ m₀).ker
    let Jreal (i : ι) := Jstr.comap (emb i)
    let j : (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingLine k) ⟶ PPlane := projectiveLabelledHyperplane (k := k) (none : Option (Fin 2))
    let Jw : (Zb).IdealSheafData := ∏ b ∈ s, ((mark b).ker.comap proj) ^ weight b
    let toY : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
    let base (i : ι) := (Jreal i).subschemeι ≫ pullback.snd uY (p i)
    let Mpre : Jstr.subscheme.Modules := siteTensor
      ((Scheme.Modules.pullback (Jstr.subschemeι ≫ toY)).obj D₀)
      ((Scheme.Modules.pullback Jstr.subschemeι).obj Jw.sheaf)
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := ⟨(Jstr.subschemeι ≫ toY) ≫ π⟩
    ∃ (r : ∀ i, (Jreal i).subscheme ⟶ Jstr.subscheme)
      (eP : ∀ i, pullback uY (p i) ≅ PPlane)
      (eR : ∀ i, (Jreal i).subscheme ≅ (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingLine k))
      (eTrace : ∀ i, (Scheme.Modules.pullback (r i)).obj Mpre ≅
        (Scheme.Modules.pullback (eR i).hom).obj (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingTwist k (weight i : ℤ)))
      (hGeom : ∀ i,
        IsPullback (Jreal i).subschemeι (r i) (emb i) Jstr.subschemeι ∧
        r i ≫ (Jstr.subschemeι ≫ toY) = base i ≫ p i ∧
        OriginalFirstPlaneCoordinates
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i (coord i) (hKer i) (eP i) ∧
        (eP i).hom ≫ Proj.toSpecCoeff (R := k) GP = pullback.snd uY (p i) ∧
        IsPullback (Jreal i).subschemeι (eR i).hom (eP i).hom j ∧
        (eR i).hom ≫ BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingGround k = base i)
      (hFin : Module.Finite k Γ(Mpre,⊤)),
      let _ : Module.Finite k Γ(Mpre,⊤) := hFin
      let rFixed (i : ι) : Γ(Mpre,⊤) →ₗ[k] Layer k (weight i) := by
        let _ : (Jreal i).subscheme.Over (Spec (CommRingCat.of k)) := ⟨base i⟩
        let _ : (r i).IsOver (Spec (CommRingCat.of k)) := ⟨by
          change r i ≫ (Jstr.subschemeι ≫ toY) ≫ π = base i
          rw [← Category.assoc, (hGeom i).2.1, Category.assoc, hbase, Category.comp_id]⟩
        exact nativeFixedOldAttachingLayerMap k (r i) Mpre (weight i) (eR i)
          (hGeom i).2.2.2.2.2 (eTrace i)
      (∀ T, outerCount rFixed T = outerOnY π p D₀ weight T) ∧
      projectedMinimum F n P₀ weight rFixed bnd

theorem geometric_minimum_of_corner [Fintype ι] [DecidableEq ι] [CharZero k]
    [IsAlgClosed k] [IsIntegral Y] [IsSeparated π] (hY : IsProper π)
    (coord : ∀ i, AxisPolynomial k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    [hCoord : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))]
    (D₀ : Y.Modules) (weight : ι → ℕ)
    {Marks : ι → Type z} (F : ∀ i, Finset (Marks i)) (n : ∀ i, Marks i → ℕ)
    (P₀ : ∀ i, Marks i → k × k) (hP₀ : ∀ i, Function.Injective (P₀ i))
    (hD₀ : HasNativeCofinalFrames D₀)
    (hFinite : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩; Module.Finite k Γ(D₀,⊤))
    (u : ℤ)
    (hb : bestCorner (outerOnY π p D₀ weight)
      (fun i => (codim (range (selectedMovedTrace F n P₀ weight i)) : ℤ)) Finset.univ ∅ u) :
    fixedOuterMinimum π p hbase A v hv I hI avoid owns coord hKer D₀ weight F n P₀
      (u + ∑ i, (finrank k (ker
        (atSites (fun a : F i => n i a.val) (fun a : F i => P₀ i a.val) (weight i))) : ℤ)) := by
  classical
  have hProper : IsProper Pu := actual_original_first_glued_to_parameter_isProper_of_etale
    (π := π) (A := A) (v := v) (hv := hv) (I := I)
    (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) hY coord hCoord
  obtain ⟨r,eP,eR,eTrace,hGeom,hFin,hr,_⟩ :=
    actual_original_first_prebase_fixed_geometric_outer_direction_selection
    (π := π) (A := A) (v := v) (hv := hv) (I := I)
    (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    D₀ hD₀ weight hProper coord hKer hCoord F n P₀ hP₀ hFinite
  have hOuter := outer_dimensions_ground
    (π := π) (A := A) (v := v) (hv := hv) (I := I)
    (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) hY coord hKer weight D₀ hD₀
  unfold fixedOuterMinimum
  intro infK s GP PPlane U Jstr Jreal j Jw toY base Mpre overY overJ
  let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := overJ
  refine ⟨r,eP,eR,eTrace,hGeom,hFin,?_⟩
  intro finOld rFixed
  let _ : Module.Finite k Γ(Mpre,⊤) := finOld
  have he : ∀ T, outerCount rFixed T = outerOnY π p D₀ weight T :=
    fun T => (hr T).trans (hOuter T)
  obtain ⟨x₀,Δ,hx,hΔ,hAll,hdense⟩ :=
    dense_minimum_of_original_corner F n P₀ weight _ u rFixed he hb
  let NN (i : ι) (a : F i) := n i a.val
  let PP (i : ι) (a : F i) := P₀ i a.val
  refine ⟨he,x₀,Δ,hx,hΔ,hAll,?_,?_⟩
  · intro a
    have hu : bestCorner (outerCount rFixed)
        (fun i => (fixedTraceCodim weight NN PP i : ℤ)) Finset.univ ∅ u := by
      rw [funext he]
      exact hb
    have hβ : fixedTraceBeta weight NN PP = fun i => finrank k
        (ker (atSites (NN i) (PP i) (weight i))) :=
      funext fun i => actual_topJetTrace_beta_dimension (NN i) (PP i) (weight i)
    have lo := fixed_seam_lower_all weight NN PP rFixed u hu a
    rw [hβ] at lo
    exact lo
  · intro x hx'
    obtain ⟨hcell,hval⟩ := hdense x hx'
    exact ⟨hcell,hval,realized_projective_seam_of_big_cell weight NN PP rFixed _ hcell⟩

end
end BiranII.JointGluing
