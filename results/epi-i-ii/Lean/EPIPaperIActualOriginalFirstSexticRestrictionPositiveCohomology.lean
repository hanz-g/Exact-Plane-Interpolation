import EPIPaperIActualOriginalFirstSexticRestrictionShortExact
import EPIPaperIActualOriginalFirstNativeStructureAllDegree
import BiranIINativeClosedImmersionCohomology
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

/-! Restriction on the very same strict old sextic gives the actual
positive-degree cohomology comparison. The normalization is the supplied
original isomorphism, not a fresh abstract curve or an arbitrary linear
equivalence. No identification with a degree -4 twist is assumed. -/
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
open EPI.ActualSiteTensorSection
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedLineSourceIso BiranII.NativeClosedImmersionCohomology
open scoped AlgebraicGeometry
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem native_right_bijective_of_left_acyclic
    (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    (S : ShortComplex X.Modules) (hS : S.ShortExact) (n : ℕ)
    (h₁ : Subsingleton (Cohomology S.X₁ n))
    (h₂ : Subsingleton (Cohomology S.X₁ (n + 1))) :
    Function.Bijective (cohomologyMapBaseLinear K X S.g n) := by
  rw [coe_cohomologyMapBaseLinear]
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, cohomologyMap_surjective hS n (n+1) rfl h₂⟩
  intro x hx
  obtain ⟨z,rfl⟩ := (exact_cohomologyMap_cohomologyMap hS n x).mp hx
  exact (congrArg _ (h₁.elim z 0)).trans (map_zero _)

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {W : Ten → Fin 2 → PowerSeries K}

/-- With the actual supplied original normalization, the positive-degree
restriction is an equivalence, with value the native derived restriction
followed by the actual closed-immersion cohomology comparison. -/
theorem actual_original_first_sextic_rational_restriction_positive_cohomology
    (V : LocalDisk.Cover Y s) (d : Separated (specialList e)) (L : FiberEquation.Limit V W)
    (E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hE : E.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V)
    (n : ℕ) (hn : 0 < n) :
    let M : (central e).Modules := originalFirstNormalWeightedLine K e
    let _ : (central e).Over (Spec (CommRingCat.of K)) := ⟨family (specialList e)⟩
    let _ : (ProjCoordinates.space K 1).Over (Spec (CommRingCat.of K)) :=
      ⟨ProjCoordinates.ground K 1⟩
    let j : ProjCoordinates.space K 1 ⟶ central e := E.inv ≫ (FiberEquation.center V).subschemeι
    let _ : IsClosedImmersion j :=
      inferInstanceAs (IsClosedImmersion (E.inv ≫ (FiberEquation.center V).subschemeι))
    ∃ hj : j.IsOver (Spec (CommRingCat.of K)),
      let _ : j.IsOver (Spec (CommRingCat.of K)) := hj
      ∃ a : Cohomology M n ≃ₗ[K] Cohomology ((Scheme.Modules.pullback j).obj M) n,
        ∀ x, a x =
          nativeCohomologyPushforwardBaseLinearEquiv j K ((Scheme.Modules.pullback j).obj M) n
            (cohomologyMapBaseLinear K (central e) (nativePushPullLineUnit j M) n x) := by
  intro M oX oJ j hClosed
  let _ : (central e).Over (Spec (CommRingCat.of K)) := oX
  let _ : (ProjCoordinates.space K 1).Over (Spec (CommRingCat.of K)) := oJ
  let _ : IsClosedImmersion j := hClosed
  have hGround : j ≫ family (specialList e) = ProjCoordinates.ground K 1 := by
    change (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ family (specialList e) = _
    rw [Category.assoc]
    change E.inv ≫ SmoothFiber.centerMap V = _
    rw [← hE,← Category.assoc,E.inv_hom_id,Category.id_comp]
  let hj : j.IsOver (Spec (CommRingCat.of K)) := ⟨hGround⟩
  refine ⟨hj,?_⟩
  let _ : j.IsOver (Spec (CommRingCat.of K)) := hj
  let I := FiberEquation.center V
  obtain ⟨b0,h0,hExact⟩ := actual_original_first_sextic_restriction_shortExact K V d L
  let b : siteTensor M I.sheaf ≅ O (central e) := b0
  let f : O (central e) ⟶ M := b.inv ≫ nativeIdealLineMultiplication I M
  let g := nativePushPullLineUnit I.subschemeι M
  have hfg : f ≫ g = 0 := h0
  let S : ShortComplex (central e).Modules := ShortComplex.mk f g hfg
  have hS : S.ShortExact := hExact
  have h₁ : Subsingleton (Cohomology S.X₁ n) :=
    actual_original_native_first_structure_positive_zero K (specialList e) d n hn
  have h₂ : Subsingleton (Cohomology S.X₁ (n+1)) :=
    actual_original_native_first_structure_positive_zero K (specialList e) d (n+1) (Nat.succ_pos n)
  have hB : Function.Bijective (cohomologyMapBaseLinear K (central e) g n) :=
    native_right_bijective_of_left_acyclic K S hS n h₁ h₂
  let a₀ := LinearEquiv.ofBijective (cohomologyMapBaseLinear K (central e) g n) hB
  let c : nativePushPullLine I.subschemeι M ≅ nativePushPullLine j M :=
    nativeClosedLineIsoOfSourceIso E.symm I.subschemeι M
  let a₁ := cohomologyBaseLinearEquivOfIso K c n
  let a₂ := nativeCohomologyPushforwardBaseLinearEquiv j K ((Scheme.Modules.pullback j).obj M) n
  refine ⟨(a₀.trans a₁).trans a₂,?_⟩
  intro x
  refine congrArg (fun y : Cohomology (nativePushPullLine j M) n => a₂ y) ?_
  change cohomologyBaseLinearEquivOfIso K c n (cohomologyMapBaseLinear K (central e) g n x) =
    cohomologyMapBaseLinear K (central e) (nativePushPullLineUnit j M) n x
  rw [cohomologyBaseLinearEquivOfIso_apply,← LinearMap.comp_apply,← cohomologyMapBaseLinear_comp]
  exact congrArg (fun z : M ⟶ nativePushPullLine j M =>
    cohomologyMapBaseLinear K (central e) z n x)
    (nativeClosedLineIsoOfSourceIso_unit E.symm I.subschemeι M)

end
end EPI.Incidence.Coble.FirstNormalNativeLine
