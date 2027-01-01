import BiranIINativeClosedSupportFramedCoefficientKernel
import BiranIINativeGroundScalarPullbackTensor
/-! On the actual selected scalar fibre the same native D₀ sections
have their literal frame coefficients, linear-combined after scalar
extension. Any one original fat marked subscheme supported in this
open tests exactly those coefficients; no abstract evaluation map. -/
namespace BiranII.NativeSelectedPulledMarkedCoefficient
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualPullbackOpenFrame
open EPI.ActualNativePulledFrameUnit EPI.ActualNativePullbackSections EPI.ActualOpenModuleFrame
open BiranII.NativeClosedSupportFramedCoefficientKernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {L : Type u} [Field L] {J : Type u} [Fintype J]

def nativeScalarPulledSectionSum
    {X Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of L))]
    (g : Y ⟶ X) (M : X.Modules) (s : J → Γ(M,⊤)) (c : J → L) :
    Γ((pullback g).obj M,⊤) :=
  ∑ j : J, (Y.baseRingToStructurePresheaf L).app (op (⊤ : Y.Opens)) (c j) •
    (show Γ((pullback g).obj M,⊤) from actualNativePullSection g M ⊤ (s j))

theorem actual_native_scalar_pulled_sum_on_frame
    {X Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of L))]
    (g : Y ⟶ X) (M : X.Modules) (U : X.Opens)
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι)
    (s : J → Γ(M,⊤)) (f : J → Γ(X,U))
    (h : ∀ j, f j • ambientCompatibleFrameSection M U e =
      M.presheaf.map U.leTop.op (s j)) (c : J → L) :
    let V := g ⁻¹ᵁ U
    let N := (pullback g).obj M
    let e' := pullbackOpenFrame g U M e
    (∑ j : J, ((Y.baseRingToStructurePresheaf L).app (op V) (c j)) * (g.app U).hom (f j)) •
      ambientCompatibleFrameSection N V e' =
      N.presheaf.map V.leTop.op (nativeScalarPulledSectionSum g M s c) := by
  intro V N e'
  let i : U ⟶ (⊤ : X.Opens) := U.leTop
  let j' : V ⟶ (⊤ : Y.Opens) := V.leTop
  let pulled (j : J) : Γ(N,⊤) := actualNativePullSection g M ⊤ (s j)
  have hmap : (Opens.map g.base).map i = j' := Subsingleton.elim _ _
  have hp (j : J) :
      N.presheaf.map j'.op (pulled j) =
        (g.app U).hom (f j) • ambientCompatibleFrameSection N V e' := by
    have hArrow := congrArg
      (fun a : V ⟶ (⊤ : Y.Opens) => N.presheaf.map a.op (pulled j)) hmap
    have hNat : actualNativePullSection g M U (M.presheaf.map i.op (s j)) =
        N.presheaf.map j'.op (pulled j) :=
      (actualNativePullSection_restrict g M i (s j)).trans hArrow
    calc
      N.presheaf.map j'.op (pulled j) =
          actualNativePullSection g M U (M.presheaf.map i.op (s j)) := hNat.symm
      _ = actualNativePullSection g M U (f j • ambientCompatibleFrameSection M U e) :=
        congrArg (fun z : Γ(M,U) => actualNativePullSection g M U z) (h j).symm
      _ = (g.app U).hom (f j) •
          actualNativePullSection g M U (ambientCompatibleFrameSection M U e) :=
        actualNativePullSection_mul g M U (f j) (ambientCompatibleFrameSection M U e)
      _ = (g.app U).hom (f j) • ambientCompatibleFrameSection N V e' :=
        congrArg (fun z : Γ(N,V) => (g.app U).hom (f j) • z)
          (actual_pullback_open_frame_ambient_section g U M e).symm
  have hSum : nativeScalarPulledSectionSum g M s c = ∑ j : J,
      (Y.baseRingToStructurePresheaf L).app (op (⊤ : Y.Opens)) (c j) • pulled j := by
    rfl
  rw [Finset.sum_smul]
  calc
    (∑ j : J, ((Y.baseRingToStructurePresheaf L).app (op V) (c j) *
        (g.app U).hom (f j)) • ambientCompatibleFrameSection N V e') =
      ∑ j : J, N.presheaf.map j'.op
        ((Y.baseRingToStructurePresheaf L).app (op (⊤ : Y.Opens)) (c j) • pulled j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        ((Y.baseRingToStructurePresheaf L).app (op V) (c j) * (g.app U).hom (f j)) •
            ambientCompatibleFrameSection N V e' =
          (Y.baseRingToStructurePresheaf L).app (op V) (c j) •
            ((g.app U).hom (f j) • ambientCompatibleFrameSection N V e') :=
          mul_smul _ _ _
        _ = (Y.baseRingToStructurePresheaf L).app (op V) (c j) •
              N.presheaf.map j'.op (pulled j) :=
          congrArg (fun z : Γ(N,V) => (Y.baseRingToStructurePresheaf L).app (op V) (c j) • z)
            (hp j).symm
        _ = N.presheaf.map j'.op
            ((Y.baseRingToStructurePresheaf L).app (op (⊤ : Y.Opens)) (c j) • pulled j) :=
          (presheaf_map_baseRingToStructurePresheaf_smul L N j' (c j) (pulled j)).symm
    _ = N.presheaf.map j'.op (∑ j : J,
        (Y.baseRingToStructurePresheaf L).app (op (⊤ : Y.Opens)) (c j) • pulled j) :=
      (map_sum (N.presheaf.map j'.op).hom _ _).symm
    _ = N.presheaf.map V.leTop.op (nativeScalarPulledSectionSum g M s c) :=
      congrArg (fun z : Γ(N,⊤) => N.presheaf.map j'.op z) hSum.symm

theorem actual_native_selected_pulled_marked_coefficient_kernel
    {X Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of L))]
    (g : Y ⟶ X) (M : X.Modules) (U : X.Opens)
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι)
    (I : Y.IdealSheafData) (hV : IsAffineOpen (g ⁻¹ᵁ U))
    (hSupp : (I.support : Set Y) ⊆ ((g ⁻¹ᵁ U) : Set Y))
    (s : J → Γ(M,⊤)) (f : J → Γ(X,U))
    (h : ∀ j, f j • ambientCompatibleFrameSection M U e =
      M.presheaf.map U.leTop.op (s j)) (c : J → L) :
    actualNativePullSection I.subschemeι ((pullback g).obj M) ⊤
      (nativeScalarPulledSectionSum g M s c) = 0 ↔
    (∑ j : J, ((Y.baseRingToStructurePresheaf L).app (op (g ⁻¹ᵁ U)) (c j)) *
      (g.app U).hom (f j)) ∈ I.sections (g ⁻¹ᵁ U) := by
  let V : Y.affineOpens := ⟨g ⁻¹ᵁ U,hV⟩
  exact actual_closed_support_frame_coefficient_mem_iff I ((pullback g).obj M) V
    (pullbackOpenFrame g U M e) hSupp (nativeScalarPulledSectionSum g M s c) _
    (actual_native_scalar_pulled_sum_on_frame g M U e s f h c)
end
end BiranII.NativeSelectedPulledMarkedCoefficient
