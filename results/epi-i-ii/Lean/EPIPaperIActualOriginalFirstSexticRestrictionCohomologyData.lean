import EPIPaperIActualOriginalFirstNativeWeightedHZero
import EPIPaperIActualOriginalFirstNativeNormalHOneCokernel
import EPIPaperIActualOriginalFirstSexticRestrictionPositiveCohomology
import BiranIINativeGroundSectionsKernel
import BiranIINativeIsoGroundGlobalSections

/-! The actual old J restriction, on its SAME supplied normalization:
the zero-degree restriction has no sections already from the actual
restriction SES and the native old J dimension-one result, independently
of an O(-4) identification. The positive restriction is the actual
derived unit followed by the verified closed immersion comparison.
No geometric normal extension class of a motion/disk is asserted. -/
namespace EPI.Incidence.Coble.FirstNormalNativeLine
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.SmoothFiber
open EPI.Incidence.Coble.FirstNormalNativeWeight
open EPI.ActualSiteTensorSection BiranII.NativeGroundSectionsKernel
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedLineSourceIso BiranII.NativeClosedImmersionCohomology
open BiranII.NativeIsoGroundGlobalSections BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.OriginalTauFirstPlaneLabels
open scoped AlgebraicGeometry
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {W : Ten → Fin 2 → PowerSeries K}

theorem actual_original_first_sextic_rational_restriction_cohomology_data
    (V : LocalDisk.Cover Y s) (d : Separated (specialList e)) (L : FiberEquation.Limit V W)
    (E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hE : E.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V) :
    let M : (central e).Modules := originalFirstNormalWeightedLine K e
    let _ : (central e).Over (Spec (CommRingCat.of K)) := ⟨family (specialList e)⟩
    let _ : (ProjCoordinates.space K 1).Over (Spec (CommRingCat.of K)) :=
      ⟨ProjCoordinates.ground K 1⟩
    let j : ProjCoordinates.space K 1 ⟶ central e := E.inv ≫ (FiberEquation.center V).subschemeι
    let _ : IsClosedImmersion j :=
      inferInstanceAs (IsClosedImmersion (E.inv ≫ (FiberEquation.center V).subschemeι))
    ∃ hj : j.IsOver (Spec (CommRingCat.of K)),
      let _ : j.IsOver (Spec (CommRingCat.of K)) := hj
      let N := (Scheme.Modules.pullback j).obj M
      Subsingleton Γ(N,⊤) ∧ Subsingleton (Cohomology N 0) ∧
      Module.Finite K (Cohomology N 1) ∧ Module.finrank K (Cohomology N 1) = 3 ∧
      ∃ r : Cohomology M 1 ≃ₗ[K] Cohomology N 1,
        ∀ x, r x = nativeCohomologyPushforwardBaseLinearEquiv j K N 1
          (cohomologyMapBaseLinear K (central e) (nativePushPullLineUnit j M) 1 x) := by
  intro M oX oJ j hClosed
  let _ : (central e).Over (Spec (CommRingCat.of K)) := oX
  let _ : (ProjCoordinates.space K 1).Over (Spec (CommRingCat.of K)) := oJ
  let _ : IsClosedImmersion j := hClosed
  obtain ⟨hj,hR⟩ := actual_original_first_sextic_rational_restriction_positive_cohomology
    K V d L E hE 1 (by decide)
  refine ⟨hj,?_⟩
  let _ : j.IsOver (Spec (CommRingCat.of K)) := hj
  obtain ⟨r,hr⟩ := hR
  let N := (Scheme.Modules.pullback j).obj M
  let I := FiberEquation.center V
  obtain ⟨b0,h0,hExact⟩ := actual_original_first_sextic_restriction_shortExact K V d L
  let b : siteTensor M I.sheaf ≅ O (central e) := b0
  let f : O (central e) ⟶ M := b.inv ≫ nativeIdealLineMultiplication I M
  let g := nativePushPullLineUnit I.subschemeι M
  have hfg : f ≫ g = 0 := h0
  let S : ShortComplex (central e).Modules := ShortComplex.mk f g hfg
  have hS : S.ShortExact := hExact
  obtain ⟨hFin,hRank⟩ := actual_original_first_native_J_HZero_dimension K e
  let _ : Module.Finite K Γ(S.X₂,⊤) := hFin
  have hRank₂ : Module.finrank K Γ(S.X₂,⊤) = 1 := hRank
  let _ : IsIntegral (central e) := actual_original_native_first_integral (specialList e) d
  have hOne : Subsingleton (Cohomology S.X₁ 1) :=
    actual_original_native_first_structure_positive_zero K (specialList e) d 1 (by decide)
  obtain ⟨eK,_hK⟩ := actual_native_ground_sections_kernel K S hS
  let g₀ := nativeActualGroundSectionsMap K S.g
  let _ : Nontrivial Γ(S.X₁,⊤) := by
    change Nontrivial Γ(central e,⊤)
    infer_instance
  let _ : Nontrivial (LinearMap.ker g₀) := eK.symm.toEquiv.nontrivial
  have hPos : 0 < Module.finrank K (LinearMap.ker g₀) :=
    (Module.finrank_pos_iff_of_free K (LinearMap.ker g₀)).mpr inferInstance
  have hLe := Submodule.finrank_le (LinearMap.ker g₀)
  have hEq : Module.finrank K (LinearMap.ker g₀) = Module.finrank K Γ(S.X₂,⊤) := by omega
  have hTop : LinearMap.ker g₀ = ⊤ := Submodule.eq_top_of_finrank_eq hEq
  have hZero (x : Γ(S.X₂,⊤)) : S.g.app ⊤ x = 0 := by
    change g₀ x = 0
    apply LinearMap.mem_ker.mp
    rw [hTop]
    exact Submodule.mem_top
  have hSur := sections_surjective hS hOne
  have hSub : Subsingleton Γ(S.X₃,⊤) := by
    constructor
    intro x y
    obtain ⟨u,rfl⟩ := hSur x
    obtain ⟨v,rfl⟩ := hSur y
    exact (hZero u).trans (hZero v).symm
  let c : nativePushPullLine I.subschemeι M ≅ nativePushPullLine j M :=
    nativeClosedLineIsoOfSourceIso E.symm I.subschemeι M
  let eΓ : Γ(S.X₃,⊤) ≃ₗ[K] Γ(N,⊤) :=
    (nativeActualModuleIsoGroundSections K c).trans
      (nativeActualPushforwardGlobalSectionsEquiv K j N)
  have hSubJ : Subsingleton Γ(N,⊤) :=
    ⟨fun x y => eΓ.symm.injective (hSub.elim _ _)⟩
  let e0 := cohomologyZeroBaseLinearEquiv K (ProjCoordinates.space K 1) N
  have hSubJ0 : Subsingleton (Cohomology N 0) :=
    ⟨fun x y => e0.injective (hSubJ.elim _ _)⟩
  obtain ⟨_eJ,eN,_hE,_hG,_hU⟩ := actual_original_first_native_normal_HOne_cokernel K e J
  let _ : Module.Finite K (Cohomology M 1) := Module.Finite.equiv eN.symm
  have hFinJ : Module.Finite K (Cohomology N 1) := Module.Finite.equiv r
  have hRankJ : Module.finrank K (Cohomology N 1) = 3 :=
    r.finrank_eq.symm.trans (eN.finrank_eq.trans (j_dim e))
  exact ⟨hSubJ,hSubJ0,hFinJ,hRankJ,r,hr⟩

end
end EPI.Incidence.Coble.FirstNormalNativeLine
