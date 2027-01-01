import BiranIIActualOriginalNativeRigidMatchingConclusion
import BiranIIActualOriginalOrdinaryInnerMarkedCharts
import BiranIIJointGeometricMinimum

/-! The same fixed old strict Rees surface and original attaching lines
chosen by A's verified fixedOuterMinimum now receive the literal native
M_phi conclusion with the actual inner strict Rees charts. This replaces
the polynomial-coordinate projectedMinimum by actual geometric equality,
without changing any selected old mark, old component, chart or line. -/
namespace BiranII.NativeOriginalFixedOuterMatching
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
universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type u} [Finite ι]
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
open JointGluing NativeOriginalOrdinaryInnerRealization NativeOriginalRigidMatchingConclusion


open OriginalOrdinaryPlaneAttachingDefects TauCeti.AlgebraicGeometry.Scheme.Modules

def fixedOuterNativeMinimum [IsAlgClosed k] [Fintype ι] [DecidableEq ι] [CharZero k]
    (coord : ∀ i, AxisPolynomial k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    (D₀ : Y.Modules) (weight : ι → ℕ)
    {Marks : ι → Type u} (F : ∀ i, Finset (Marks i)) (n : ∀ i, Marks i → ℕ)
    (P₀ : ∀ i, Marks i → k × k)
    (C : ∀ i, OriginalInnerMarkedCharts k (fun a : F i => P₀ i a.val))
    (bnd : ℤ) : Prop :=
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
      let _ : ∀ i, (Jreal i).subscheme.Over (Spec (CommRingCat.of k)) := fun i => ⟨base i⟩
      let _ : ∀ i, (r i).IsOver (Spec (CommRingCat.of k)) := fun i => ⟨by
        change r i ≫ (Jstr.subschemeι ≫ toY) ≫ π = base i
        rw [← Category.assoc, (hGeom i).2.1, Category.assoc, hbase, Category.comp_id]⟩
      let B : ι → Scheme.{u} := fun i => (C i).B
      let b : ∀ i : ι, B i ⟶ PPlane := fun i => (C i).toPlane
      let rB : ∀ i : ι, B i ⟶ Spec (CommRingCat.of k) := fun i => (C i).ground
      let D : ∀ i, (B i).IdealSheafData := fun i => (C i).attaching
      let L : ∀ i, (B i).Modules := fun i => (C i).signedLine (fun a : F i => n i a.val) (weight i)
      let Lminus : ∀ i, (B i).Modules := fun i => (C i).signedLine (fun a : F i => n i a.val) ((weight i : ℤ)-1)
      originalNativeRigidMatchingConclusion k Mpre (fun i => (Jreal i).subscheme) r weight eR
        B (fun _ => PPlane) rB b (fun _ => 𝟙 PPlane) D L Lminus
        (fun i => jetLength (fun q : F i => n i q.val)) (outerOnY π p D₀ weight) bnd

theorem actual_original_fixed_outer_native_minimum [IsAlgClosed k] [Fintype ι] [DecidableEq ι] [CharZero k]
    (coord : ∀ i, AxisPolynomial k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    (D₀ : Y.Modules) (weight : ι → ℕ)
    {Marks : ι → Type u} (F : ∀ i, Finset (Marks i)) (n : ∀ i, Marks i → ℕ)
    (P₀ : ∀ i, Marks i → k × k)
    (C : ∀ i, OriginalInnerMarkedCharts k (fun a : F i => P₀ i a.val))
    (bnd : ℤ)
    (hOld : fixedOuterMinimum π p hbase A v hv I hI avoid owns coord hKer D₀ weight F n P₀ bnd)
    (hOrd : let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
      ∀ i, OrdinaryCanonicalAttachingDefects k (C i).ground (C i).toPlane
      (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)))
      (C i).attaching
      ((C i).signedLine (fun a : F i => n i a.val) (weight i))
      ((C i).signedLine (fun a : F i => n i a.val) ((weight i : ℤ)-1))
      (Finset.univ : Finset (F i)) (fun a : F i => P₀ i a.val)
      (fun a : F i => n i a.val) (weight i))
    (hMax : maximumAt (defects (outerOnY π p D₀ weight)
      (fun i => (jetLength (fun a : F i => n i a.val) : ℤ) - tri (weight i))
      (fun i => (finrank k (ker (atSites (fun a : F i => n i a.val)
        (fun a : F i => P₀ i a.val) (weight i))) : ℤ))
      (fun i => (finrank k (Targets k (fun a : F i => n i a.val) ⧸
        range (atSites (fun a : F i => n i a.val) (fun a : F i => P₀ i a.val) (weight i+1))) : ℤ))) bnd) :
    fixedOuterNativeMinimum π p hbase A v hv I hI avoid owns coord hKer D₀ weight F n P₀ C bnd := by
  classical
  unfold fixedOuterNativeMinimum
  intro infK s GP PPlane U Jstr Jreal j Jw toY base Mpre overY overJ
  let _ : Infinite k := infK
  let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := overJ
  obtain ⟨r,eP,eR,eTrace,hGeom,hFin,h⟩ := hOld
  refine ⟨r,eP,eR,eTrace,hGeom,hFin,?_⟩
  intro finOld rFixed
  let _ : Module.Finite k Γ(Mpre,⊤) := finOld
  obtain ⟨hRead,hMin⟩ := h
  refine ⟨hRead,?_⟩
  intro overR overMap B b rB D L Lminus
  let _ : ∀ i, (Jreal i).subscheme.Over (Spec (CommRingCat.of k)) := overR
  let _ : ∀ i, (r i).IsOver (Spec (CommRingCat.of k)) := overMap
  have hW (i : ι) : (eR i).hom ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) = base i :=
    (hGeom i).2.2.2.2.2
  exact actual_original_native_rigid_matching_conclusion k Mpre
    (fun i => (Jreal i).subscheme) r weight eR hW eTrace B (fun _ => PPlane) rB b
    (fun _ => 𝟙 PPlane) D L Lminus F P₀ n hOrd (outerOnY π p D₀ weight) bnd hMin hMax

end
end BiranII.NativeOriginalFixedOuterMatching
