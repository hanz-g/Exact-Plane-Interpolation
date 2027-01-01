import BiranIIOriginalTauLocalizedOrderedCenter
import BiranIIOriginalPhysicalNativeTauArmIso
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Realize the same physical localized marked center as a closed
subscheme of the actual open inside the original native central τ arm. -/
namespace BiranII.OriginalNativeTauShrunkCenter

open AlgebraicGeometry CategoryTheory
open BiranII.OriginalMarkedCentralTauOpen BiranII.OriginalMarkedTrueCentralArm
open BiranII.OriginalPhysicalTauParameter BiranII.OriginalPhysicalToNativeTauArm
open BiranII.OriginalPhysicalNativeTauArmIso BiranII.OriginalTauLocalizedMarkedKernel

set_option autoImplicit false

noncomputable section
universe u v
variable {R : Type u} [CommRing R] (τ : R) (hτ : τ ≠ 0) (D : R)

local notation "A₀" => tauClosedRing τ hτ
local notation "L₀" => actualClosedTauLocalizedRing τ hτ D
local notation "B₀" => R ⧸ Ideal.span (Set.singleton τ : Set R)
local notation "μ" => Ideal.Quotient.mk (Ideal.span (Set.singleton τ : Set R))
local notation "B_D" => Localization.Away (μ D)

def actualNativeTauShrunkOpenι :
    Spec (.of L₀) ⟶ originalMarkedFirstFiberTauArm τ hτ :=
  Spec.map (CommRingCat.ofHom (algebraMap A₀ L₀)) ≫ (originalPhysicalTauIsoNativeArm τ hτ).hom

theorem actual_native_tau_shrunk_isOpenImmersion :
    IsOpenImmersion (actualNativeTauShrunkOpenι τ hτ D) := by
  unfold actualNativeTauShrunkOpenι
  infer_instance

variable [IsDomain R]

theorem original_native_tau_shrunk_mark_same (q : Fin 2 → R) :
    Spec.map (CommRingCat.ofHom (actualLocalizedClosedTauMarkEval τ hτ D q)) ≫
        actualNativeTauShrunkOpenι τ hτ D =
      Spec.map (CommRingCat.ofHom (algebraMap B₀ B_D)) ≫
        markedSectionIntoOriginalFirstFiberTauArm τ hτ q := by
  let l : A₀ →+* L₀ := algebraMap A₀ L₀
  let b : B₀ →+* B_D := algebraMap B₀ B_D
  let ψ : A₀ →+* B₀ := tauMarkedClosedEval τ hτ q
  let ψD : L₀ →+* B_D := actualLocalizedClosedTauMarkEval τ hτ D q
  let e := originalPhysicalTauIsoNativeArm τ hτ
  have hRing : ψD.comp l = b.comp ψ :=
    RingHom.ext (actual_localized_closed_tau_mark_on_base τ hτ D q)
  have hSpec : Spec.map (CommRingCat.ofHom ψD) ≫ Spec.map (CommRingCat.ofHom l) =
      Spec.map (CommRingCat.ofHom b) ≫ Spec.map (CommRingCat.ofHom ψ) :=
    (Spec.map_comp (CommRingCat.ofHom l) (CommRingCat.ofHom ψD)).symm.trans
      ((congrArg (fun f : A₀ →+* B_D => Spec.map (CommRingCat.ofHom f)) hRing).trans
        (Spec.map_comp (CommRingCat.ofHom ψ) (CommRingCat.ofHom b)))
  have hmark : Spec.map (CommRingCat.ofHom ψ) ≫ e.hom =
      markedSectionIntoOriginalFirstFiberTauArm τ hτ q :=
    (congrArg (Spec.map (CommRingCat.ofHom ψ) ≫ ·)
      (original_physical_tau_iso_hom_is_forward τ hτ)).trans
      (physical_tau_original_same_mark_via_comparison τ hτ q)
  change Spec.map (CommRingCat.ofHom ψD) ≫ (Spec.map (CommRingCat.ofHom l) ≫ e.hom) =
    Spec.map (CommRingCat.ofHom b) ≫ markedSectionIntoOriginalFirstFiberTauArm τ hτ q
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ e.hom) hSpec).trans
      ((Category.assoc _ _ _).trans (congrArg (Spec.map (CommRingCat.ofHom b) ≫ ·) hmark)))

variable {ι : Type v} (q : ι → Fin 2 → R)

abbrev actualNativeTauShrunkCenterIdeal : Ideal L₀ :=
  ⨅ i, RingHom.ker (actualLocalizedClosedTauMarkEval τ hτ D (q i))

def actualNativeTauShrunkCenterι :
    Spec (.of (L₀ ⧸ actualNativeTauShrunkCenterIdeal τ hτ D q)) ⟶ Spec (.of L₀) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (actualNativeTauShrunkCenterIdeal τ hτ D q)))

theorem actual_native_tau_shrunk_center_isClosedImmersion :
    IsClosedImmersion (actualNativeTauShrunkCenterι τ hτ D q) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

def actualNativeTauShrunkMarkThroughCenter (i : ι) :
    (L₀ ⧸ actualNativeTauShrunkCenterIdeal τ hτ D q) →+* B_D :=
  Ideal.Quotient.lift (actualNativeTauShrunkCenterIdeal τ hτ D q)
    (actualLocalizedClosedTauMarkEval τ hτ D (q i)) (fun _ hz =>
      RingHom.mem_ker.mp
        ((iInf_le (fun j => RingHom.ker (actualLocalizedClosedTauMarkEval τ hτ D (q j))) i) hz))

theorem actual_native_tau_shrunk_center_contains_same_mark (i : ι) :
    (Spec.map (CommRingCat.ofHom (actualNativeTauShrunkMarkThroughCenter τ hτ D q i)) ≫
        actualNativeTauShrunkCenterι τ hτ D q) ≫ actualNativeTauShrunkOpenι τ hτ D =
      Spec.map (CommRingCat.ofHom (algebraMap B₀ B_D)) ≫
        markedSectionIntoOriginalFirstFiberTauArm τ hτ (q i) := by
  let J := actualNativeTauShrunkCenterIdeal τ hτ D q
  let m := Ideal.Quotient.mk J
  let e := actualNativeTauShrunkMarkThroughCenter τ hτ D q i
  have he : e.comp m = actualLocalizedClosedTauMarkEval τ hτ D (q i) :=
    Ideal.Quotient.lift_comp_mk _ _ _
  have hs : Spec.map (CommRingCat.ofHom e) ≫ actualNativeTauShrunkCenterι τ hτ D q =
      Spec.map (CommRingCat.ofHom (actualLocalizedClosedTauMarkEval τ hτ D (q i))) :=
    (Spec.map_comp (CommRingCat.ofHom m) (CommRingCat.ofHom e)).symm.trans
      (congrArg (fun f : L₀ →+* B_D => Spec.map (CommRingCat.ofHom f)) he)
  exact (congrArg (· ≫ actualNativeTauShrunkOpenι τ hτ D) hs).trans
    (original_native_tau_shrunk_mark_same τ hτ D (q i))

end
end BiranII.OriginalNativeTauShrunkCenter
