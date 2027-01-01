import EPI.SeamBlowBaseOver

/-! Identify the pullback with the surface for any prescribed list of images of the sections, including both projections and the exceptional ideal. -/
namespace EPI.Incidence.Coble.BlowBase
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.PlaneBase
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable (σ : R →+* S) (d : Separated W)
def Fiber (W : Ten → Fin 2 → R) (σ : R →+* S) (U : Ten → Fin 2 → S) : Prop :=
  Separated U ∧ ∃ t : Surface U ⟶ Surface W,
    IsPullback t (BlowCenter.family U) (BlowCenter.family W) (ofRing σ) ∧
    IsPullback (down U) t (planeMap σ) (down W) ∧
    (BlowCenter.exceptional W).comap t = BlowCenter.exceptional U

theorem fiber {U : Ten → Fin 2 → S} (d : Separated W) (h : PlaneBase.change σ W = U) :
    Fiber W σ U := by
  subst U
  exact ⟨apart σ d,transfer σ d,surface_square σ d,over_plane σ d,exceptional_change σ d⟩

theorem recover {U : Ten → Fin 2 → S} (h : Fiber W σ U) :
    ∃ e : Surface U ≅ pullback (BlowCenter.family W) (ofRing σ),
      e.hom ≫ pullback.snd _ _ = BlowCenter.family U ∧
      (e.hom ≫ pullback.fst _ _) ≫ down W = down U ≫ planeMap σ ∧
      (BlowCenter.exceptional W).comap (e.hom ≫ pullback.fst _ _) = BlowCenter.exceptional U := by
  obtain ⟨_,t,p,b,c⟩ := h
  refine ⟨p.isoPullback,p.isoPullback_hom_snd,?_⟩
  rw [p.isoPullback_hom_fst]
  exact ⟨b.w.symm,c⟩

end
end EPI.Incidence.Coble.BlowBase
