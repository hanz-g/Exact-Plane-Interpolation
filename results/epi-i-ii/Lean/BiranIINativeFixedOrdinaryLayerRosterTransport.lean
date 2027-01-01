import BiranIIOriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps

namespace BiranII.NativeFixedOrdinaryLayerRosterTransport
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSecondSelectedFixedMarkedLayerMaps
open BiranII.OriginalSecondSelectedFixedMarkedOrdinaryInnerLayerMaps
open BiranII.OriginalOrdinaryInnerPlaneMarkedRoster BiranII.OriginalOrdinaryPlaneAttachingDefects
open BiranII.NativeOrdinaryInnerFixedLayerComparison
open BiranII.NativeCentralFixedOuterLayerMap BiranII.NativeIsoGroundGlobalSections
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeClosedLineDiagram
open BiranII.NativeCentralMultiSeam BiranII.NativeTopJetTraceMotion
open BiranII.NativeSelectedClosedLineLinearEqualizer
open BiranII.NativeAttachingBinaryProjectiveFractions
open BiranII Module LinearMap
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w v
def NativeFixedOrdinaryLayerRosterOnActualMaps
    (K : Type u) [Field K] [Infinite K]
    {X X₀ : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    {ι : Type w} (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (M : X.Modules) (I₀ : X₀.IdealSheafData)
    [I₀.subscheme.Over (Spec (CommRingCat.of K))]
    (M₀ : I₀.subscheme.Modules) (d : ι → ℕ)
    (rFixed : ∀ i, Γ(M₀,⊤) →ₗ[K] Layer K (d i))
    (W : ∀ i, Submodule K (Layer K (d i)))
    {Marks : ι → Type v} (s : ∀ i, Finset (Marks i)) (p : ∀ i, Marks i → K × K)
    (n : ∀ i, Marks i → ℕ) : Prop :=
  ∃ (eSource : Γ(M₀,⊤) ≃ₗ[K] nativeClosedGlobalLine I M)
    (eT : ∀ i, nativeClosedGlobalLine (I ⊔ J i) M ≃ₗ[K] Layer K (d i)),
    (∀ i x, eT i (nativeCentralStrictMap K I J M i (eSource x)) = rFixed i x) ∧
    (∀ i, (range (nativeCentralVerticalMap K I J M i)).map (eT i).toLinearMap = W i) ∧
    (∀ i, OrdinaryInnerPlaneMarkedWitness K (fun a : s i => p i a.val) (fun a : s i => n i a.val) (d i) ∧
      (∀ {O Eord : Scheme.{u}}
        (rO : O ⟶ Spec (CommRingCat.of K)) (bOrd : O ⟶ Eord)
        (wOrd : Eord ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) K))
        (Dord : O.IdealSheafData) (Lord Lminus : O.Modules),
        OrdinaryCanonicalAttachingDefects K rO bOrd wOrd Dord Lord Lminus
          (Finset.univ : Finset (s i)) (fun a : s i => p i a.val)
          (fun a : s i => n i a.val) (d i) →
        OrdinaryInnerFixedLayerComparison K I (J i) M rO Dord Lord Lminus (s i) (p i) (n i) (d i) (eT i)))

theorem actual_native_fixed_ordinary_layer_roster_transport
    (K : Type u) [Field K] [Infinite K]
    {X X₀ : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    {ι : Type w} (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (M : X.Modules) (I₀ : X₀.IdealSheafData)
    [I₀.subscheme.Over (Spec (CommRingCat.of K))]
    [I.subscheme.Over (Spec (CommRingCat.of K))]
    [I.subschemeι.IsOver (Spec (CommRingCat.of K))]
    (eX : I.subscheme ≅ I₀.subscheme) [eX.hom.IsOver (Spec (CommRingCat.of K))]
    (M₀ : I₀.subscheme.Modules)
    (eM : (Scheme.Modules.pullback I.subschemeι).obj M ≅
      (Scheme.Modules.pullback eX.hom).obj M₀)
    (R : ι → Scheme.{u}) [∀ i, (R i).Over (Spec (CommRingCat.of K))]
    (rOld : ∀ i, R i ⟶ I₀.subscheme) [∀ i, (rOld i).IsOver (Spec (CommRingCat.of K))]
    (d : ι → ℕ)
    (eOld : ∀ i, NativeFixedOldAttachingTwistData (k' := K) (rOld i) M₀ (d i))
    (hW : ∀ i, (eOld i).Grounded (R i ↘ Spec (CommRingCat.of K)))
    {Marks : ι → Type v} (s : ∀ i, Finset (Marks i)) (p : ∀ i, Marks i → K × K)
    (n : ∀ i, Marks i → ℕ)
    (hLayer : ∀ i, NativeFixedMarkedOrdinaryLayerConclusion K (X := X) (X₀ := X₀) (R₀ := R i)
      I J M I₀ eX M₀ eM i (rOld i) (d i) (eOld i) (hW i) (s i) (p i) (n i)) :
    let rFixed (i : ι) : Γ(M₀,⊤) →ₗ[K] Layer K (d i) :=
      nativeFixedOldAttachingLayerMap K (rOld i) M₀ (d i) (eOld i).plane (hW i) (eOld i).iso
    let W (i : ι) := LinearMap.range (topJetTrace (fun a : s i => n i a.val) (fun a : s i => p i a.val) (d i))
    NativeFixedOrdinaryLayerRosterOnActualMaps K I J M I₀ M₀ d rFixed W s p n := by
  classical
  intro rFixed W
  let Eiso := (nativeActualIsoPullbackGroundSections K eX M₀).trans
    (nativeActualModuleIsoGroundSections K eM.symm)
  let eSource : Γ(M₀,⊤) ≃ₗ[K] nativeClosedGlobalLine I M :=
    Eiso.trans (nativeActualPushforwardGlobalSectionsEquiv K I.subschemeι
      ((Scheme.Modules.pullback I.subschemeι).obj M)).symm
  have hEach (i : ι) : ∃ eT : nativeClosedGlobalLine (I ⊔ J i) M ≃ₗ[K] Layer K (d i),
      (∀ x, eT (nativeCentralStrictMap K I J M i (eSource x)) = rFixed i x) ∧
      (range (nativeCentralVerticalMap K I J M i)).map eT.toLinearMap = W i ∧
      OrdinaryInnerPlaneMarkedWitness K (fun a : s i => p i a.val) (fun a : s i => n i a.val) (d i) ∧
      (∀ {O Eord : Scheme.{u}}
        (rO : O ⟶ Spec (CommRingCat.of K)) (bOrd : O ⟶ Eord)
        (wOrd : Eord ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) K))
        (Dord : O.IdealSheafData) (Lord Lminus : O.Modules),
        OrdinaryCanonicalAttachingDefects K rO bOrd wOrd Dord Lord Lminus
          (Finset.univ : Finset (s i)) (fun a : s i => p i a.val)
          (fun a : s i => n i a.val) (d i) →
        OrdinaryInnerFixedLayerComparison K I (J i) M rO Dord Lord Lminus (s i) (p i) (n i) (d i) eT) :=
    hLayer i
  choose eT hOuter hRange hOrdinary using hEach
  exact ⟨eSource,eT,hOuter,hRange,hOrdinary⟩
end
end BiranII.NativeFixedOrdinaryLayerRosterTransport
