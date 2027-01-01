import BiranIIOriginalSecondSelectedFixedMarkedLayerMaps

/-! Unpack the exact already checked per-mark simultaneous map
predicate on one fixed selected strict-line isomorphism. One common
source isomorphism works for every mark, and the exact original fixed
old-layer map and the actual moved vertical range are retained. -/
namespace BiranII.NativeFixedMarkedLayerRosterTransport
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSecondSelectedFixedMarkedLayerMaps
open BiranII.NativeCentralFixedOuterLayerMap BiranII.NativeIsoGroundGlobalSections
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeClosedLineDiagram
open BiranII.NativeCentralMultiSeam BiranII.NativeTopJetTraceMotion
open BiranII.NativeSelectedClosedLineLinearEqualizer
open BiranII.NativeAttachingBinaryProjectiveFractions
open BiranII Module LinearMap
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w v
theorem actual_native_fixed_marked_layer_roster_transport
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
    (hLayer : ∀ i, NativeFixedMarkedLayerConclusion K (X := X) (X₀ := X₀) (R₀ := R i)
      I J M I₀ eX M₀ eM i (rOld i) (d i) (eOld i) (hW i) (s i) (p i) (n i)) :
    let rFixed (i : ι) : Γ(M₀,⊤) →ₗ[K] Layer K (d i) :=
      nativeFixedOldAttachingLayerMap K (rOld i) M₀ (d i) (eOld i).plane (hW i) (eOld i).iso
    let W (i : ι) := LinearMap.range (topJetTrace (fun a : s i => n i a.val) (fun a : s i => p i a.val) (d i))
    ∃ (eSource : Γ(M₀,⊤) ≃ₗ[K] nativeClosedGlobalLine I M)
      (eT : ∀ i, nativeClosedGlobalLine (I ⊔ J i) M ≃ₗ[K] Layer K (d i)),
      (∀ i x, eT i (nativeCentralStrictMap K I J M i (eSource x)) = rFixed i x) ∧
      (∀ i, (range (nativeCentralVerticalMap K I J M i)).map (eT i).toLinearMap = W i) := by
  classical
  intro rFixed W
  let Eiso := (nativeActualIsoPullbackGroundSections K eX M₀).trans
    (nativeActualModuleIsoGroundSections K eM.symm)
  let eSource : Γ(M₀,⊤) ≃ₗ[K] nativeClosedGlobalLine I M :=
    Eiso.trans (nativeActualPushforwardGlobalSectionsEquiv K I.subschemeι
      ((Scheme.Modules.pullback I.subschemeι).obj M)).symm
  have hEach (i : ι) : ∃ eT : nativeClosedGlobalLine (I ⊔ J i) M ≃ₗ[K] Layer K (d i),
      (∀ x, eT (nativeCentralStrictMap K I J M i (eSource x)) = rFixed i x) ∧
      (range (nativeCentralVerticalMap K I J M i)).map eT.toLinearMap = W i :=
    hLayer i
  choose eT hOuter hRange using hEach
  exact ⟨eSource,eT,hOuter,hRange⟩
end
end BiranII.NativeFixedMarkedLayerRosterTransport
