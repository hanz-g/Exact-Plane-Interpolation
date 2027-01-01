import EPIActualNativeOpenTensorPairFrame
import EPISchemeNativeCoverFrameCocycleIso

/-! Product of two frame families on the same actual native open cover.
Use the checked literal site tensor frame and pure-section restriction;
no product geometry or new monoidal structure is assumed. -/
noncomputable section
namespace EPI.ActualNativeTensorCover
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} {ι : Type u} {C : ι → X.Opens}
variable {M N : X.Modules}
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf

def nativeTensorCoverFrames
    (F : NativeCoverFrames C M) (G : NativeCoverFrames C N)
    (e : ∀ i, O (C i).toScheme ≅ M.restrict (C i).ι)
    (d : ∀ i, O (C i).toScheme ≅ N.restrict (C i).ι)
    (he : ∀ i, F.frame i = ambientCompatibleFrameSection M (C i) (e i))
    (hd : ∀ i, G.frame i = ambientCompatibleFrameSection N (C i) (d i)) :
    NativeCoverFrames C (siteTensor M N) where
  frame i := pureSection M N (C i) (F.frame i) (G.frame i)
  basis i V hV := by
    have hb : pureSection M N (C i) (F.frame i) (G.frame i) =
      ambientCompatibleFrameSection (siteTensor M N) (C i)
        (actualNativeOpenTensorPairFrame M N (C i) (e i) (d i)) :=
      (congrArg₂ (pureSection M N (C i)) (he i) (hd i)).trans
        (actual_native_open_tensor_pair_frame_is_pure M N (C i) (e i) (d i)).symm
    rw [hb]
    exact ambientCompatibleFrameSection_bijective (siteTensor M N) (C i)
      (actualNativeOpenTensorPairFrame M N (C i) (e i) (d i)) V hV

theorem native_tensor_cover_frame_value
    (F : NativeCoverFrames C M) (G : NativeCoverFrames C N)
    (e : ∀ i, O (C i).toScheme ≅ M.restrict (C i).ι)
    (d : ∀ i, O (C i).toScheme ≅ N.restrict (C i).ι)
    (he : ∀ i, F.frame i = ambientCompatibleFrameSection M (C i) (e i))
    (hd : ∀ i, G.frame i = ambientCompatibleFrameSection N (C i) (d i)) (i : ι) :
    (nativeTensorCoverFrames F G e d he hd).frame i =
      pureSection M N (C i) (F.frame i) (G.frame i) := rfl

theorem native_tensor_cover_pair_scalar
    (F : NativeCoverFrames C M) (G : NativeCoverFrames C N)
    (e : ∀ i, O (C i).toScheme ≅ M.restrict (C i).ι)
    (d : ∀ i, O (C i).toScheme ≅ N.restrict (C i).ι)
    (he : ∀ i, F.frame i = ambientCompatibleFrameSection M (C i) (e i))
    (hd : ∀ i, G.frame i = ambientCompatibleFrameSection N (C i) (d i))
    (i j : ι) (a b : Γ(X,C i ⊓ C j))
    (hM : F.on j (C i ⊓ C j) inf_le_right = a • F.on i (C i ⊓ C j) inf_le_left)
    (hN : G.on j (C i ⊓ C j) inf_le_right = b • G.on i (C i ⊓ C j) inf_le_left) :
    (nativeTensorCoverFrames F G e d he hd).on j (C i ⊓ C j) inf_le_right =
      (a*b) • (nativeTensorCoverFrames F G e d he hd).on i (C i ⊓ C j) inf_le_left := by
  let T := C i ⊓ C j
  let u : T ⟶ C i := homOfLE inf_le_left
  let v : T ⟶ C j := homOfLE inf_le_right
  change (siteTensor M N).presheaf.map v.op (pureSection M N (C j) (F.frame j) (G.frame j)) =
    (a*b) • (siteTensor M N).presheaf.map u.op (pureSection M N (C i) (F.frame i) (G.frame i))
  rw [pureSection_restrict, pureSection_restrict]
  exact (congrArg₂ (pureSection M N T) hM hN).trans (pureSection_smul_smul M N T a b _ _)

theorem mapped_unit_zpow_add {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (y : Rˣ) (m n : ℤ) :
    f (↑(y^m) : R) * f (↑(y^n) : R) = f (↑(y^(m+n)) : R) := by
  rw [zpow_add]
  exact (map_mul f _ _).symm

theorem mapped_unit_pow_add {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (y : Rˣ) (m n : ℕ) :
    f (↑(y^m) : R) * f (↑(y^n) : R) = f (↑(y^(m+n)) : R) := by
  rw [pow_add]
  exact (map_mul f _ _).symm

end EPI.ActualNativeTensorCover
