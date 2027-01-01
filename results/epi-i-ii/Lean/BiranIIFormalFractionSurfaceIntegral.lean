import BiranIIFormalFractionAffineIntegral
import EPIActualOpenCoverIntegral
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The genuine original arbitrary integral surface remains integral
after base change to the particular complete-DVR fraction field.
Proof by its literal pullback affine cover, with every actual
reference intersection lifted by the surjective projection. No
geometric-integrality assumption and no substitution of a model Y. -/
namespace BiranII.FormalFractionSurfaceIntegral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII.FormalFractionAffineIntegral
open EPI.ActualOpenCoverIntegral
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "L" => (FractionRing (PowerSeries k))
local notation "g" => (Spec.map (CommRingCat.ofHom (algebraMap k L)))

theorem actual_formal_fraction_original_surface_integral
    {Y : Scheme.{u}} [IsIntegral Y] (π : Y ⟶ Spec (CommRingCat.of k)) :
    IsIntegral (pullback π g) := by
  let X := pullback π g
  let p : X ⟶ Y := pullback.fst π g
  let _ : Surjective g := inferInstance
  let _ : Surjective p := inferInstanceAs (Surjective (pullback.fst π g))
  let C₀ : Y.OpenCover := Y.affineCover
  let C : X.OpenCover := C₀.pullback₁ p
  let R₀ (i : C₀.I₀) : Y.Opens := Scheme.Hom.opensRange (C₀.f i) (H := C₀.map_prop i)
  let R₁ (i : C.I₀) : X.Opens := Scheme.Hom.opensRange (C.f i) (H := C.map_prop i)
  have hInt (i : C.I₀) (hi : Nonempty (C.X i)) : IsIntegral (C.X i) := by
    let U := C₀.X i
    let _ : IsAffine U := by
      change IsAffine (Y.affineCover.X i)
      exact Scheme.isAffine_affineCover Y i
    have hU : Nonempty U := Nonempty.map (pullback.snd p (C₀.f i)) hi
    let _ : IsIntegral U :=
      @isIntegral_of_isOpenImmersion U Y (C₀.f i) (C₀.map_prop i) inferInstance hU
    have H : IsPullback (pullback.snd p (C₀.f i))
        (pullback.fst p (C₀.f i) ≫ pullback.snd π g) (C₀.f i ≫ π) g :=
      ((IsPullback.of_hasPullback p (C₀.f i)).flip).paste_vert
        (IsPullback.of_hasPullback π g)
    have hInt' : IsIntegral (pullback (C₀.f i ≫ π) g) :=
      actual_formal_fraction_affine_pullback_integral k (C₀.f i ≫ π)
    exact @IsIntegral.of_isIso _ _ hInt' H.isoPullback.inv (Iso.isIso_inv H.isoPullback)
  have hRange (i : C.I₀) : R₁ i = p ⁻¹ᵁ R₀ i := by
    let _ : IsOpenImmersion (C₀.f i) := C₀.map_prop i
    exact Scheme.Hom.opensRange_pullbackFst (C₀.f i) p
  obtain ⟨x,_hx⟩ := p.surjective (Classical.choice (inferInstance : Nonempty Y))
  obtain ⟨j,zj,_hzj⟩ := C.exists_eq x
  have hMeet (i : C.I₀) (hi : Nonempty (C.X i)) :
      ∃ z : C.X i, C.f i z ∈ (C.f j).opensRange := by
    let zi : C.X i := Classical.choice hi
    let yi := pullback.snd p (C₀.f i) zi
    let yj := pullback.snd p (C₀.f j) zj
    have hI' : (R₀ i : Set Y).Nonempty :=
      ⟨C₀.f i yi,show (C₀.f i yi) ∈ Set.range (C₀.f i) from ⟨yi,rfl⟩⟩
    have hJ' : (R₀ j : Set Y).Nonempty :=
      ⟨C₀.f j yj,show (C₀.f j yj) ∈ Set.range (C₀.f j) from ⟨yj,rfl⟩⟩
    obtain ⟨y,hyI,hyJ⟩ :=
      nonempty_preirreducible_inter (R₀ i).isOpen (R₀ j).isOpen hI' hJ'
    obtain ⟨z,hz⟩ := p.surjective y
    have hzI : z ∈ R₁ i := by
      rw [hRange]
      exact (Scheme.Hom.mem_preimage p).mpr (hz.symm ▸ hyI)
    have hzJ : z ∈ R₁ j := by
      rw [hRange]
      exact (Scheme.Hom.mem_preimage p).mpr (hz.symm ▸ hyJ)
    obtain ⟨w,hw⟩ := (show z ∈ Set.range (C.f i) from hzI)
    exact ⟨w,hw.symm ▸ hzJ⟩
  exact integral_of_reference_open_cover C hInt j ⟨zj⟩ hMeet

end
end BiranII.FormalFractionSurfaceIntegral
