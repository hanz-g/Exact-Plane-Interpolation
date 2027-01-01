import EPI.SeamExceptionalWeightProduct

/-! Each individual exceptional ideal pulls back correctly, including under nonflat specializations. -/
namespace EPI.Incidence.Coble.ExceptionalWeight
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.Saturation
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {i k : Fin 2} {j l : Ten}
variable {U : Ten → Fin 2 → S}
variable (σ : R →+* S)

theorem single_square (w : Fin 2 → R) :
    IsPullback (markedPoint (σ ∘ w)) (PlaneBase.ofRing σ) (BlowBase.planeMap σ)
      (markedPoint w) := by
  have r : IsPullback (markedPoint (σ ∘ w) ≫ ProjectiveMarks.base S)
      (PlaneBase.ofRing σ) (PlaneBase.ofRing σ) (markedPoint w ≫ ProjectiveMarks.base R) := by
    rw [to_base,to_base]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact r.of_right (PlaneBase.on_section σ w) (BlowBase.plane_square σ).flip

theorem point_change (t : Surface U ⟶ Surface W)
    (p : t ≫ down W = down U ≫ BlowBase.planeMap σ)
    (m : PlaneBase.change σ W = U) (j : Ten) :
    (point W j).comap t = point U j := by
  have h : U j = σ ∘ (W j) := congrFun m.symm j
  rw [point,point,← comap_comp,p,comap_comp,h,← PlaneBase.pull_ideal (single_square σ (W j))]

theorem weight_change (t : Surface U ⟶ Surface W)
    (p : t ≫ down W = down U ≫ BlowBase.planeMap σ)
    (m : PlaneBase.change σ W = U) (n : Ten → ℕ) :
    (weight W n).comap t = weight U n := by
  rw [weight,weight,comap_prod]
  exact Finset.prod_congr rfl (fun j _ => by rw [comap_pow,point_change σ t p m])

end
end EPI.Incidence.Coble.ExceptionalWeight
