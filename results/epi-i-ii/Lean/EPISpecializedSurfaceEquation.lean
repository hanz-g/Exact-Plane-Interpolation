import EPIRadialReadback

/-! Actual equality on the base-changed surface implies equality of plane equations. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPI.Incidence.Marked hiding X
open EPIPaperI.CriticalProjectiveX0WeightFrame
open ProjectiveMarks RadialChart BlowCenter BlowBase TwoWeights Bridge ReesChange
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {R S : Type u} [CommRing R] [CommRing S] {W : Ten → Fin 2 → R}
variable {j : Ten} {n : ℕ}

variable [IsDomain S] (σ : R →+* S) (d : Separated W)

theorem special_zero (F : planeGrading R n)
    (h : (transfer σ d).pullbackSections (upstairs W n) ⊤ (raised W F) = 0) :
    MvPolynomial.map σ (value F) = 0 := by
  let c := PlaneBase.apart σ d
  let L := chooseAll c 0
  let e := entry c L 0
  have k : (e ≫ transfer σ d).pullbackSections (upstairs W n) ⊤ (raised W F) = 0 :=
    (comp_zero e (transfer σ d) rfl _ _).mp (by
      rw [h]
      exact (e.pullbackSections _ ⊤).map_zero)
  have q := (read_on_spec _ _ (transfer_test σ d L 0) F).mp k
  exact radialRead_inj L 0 (q.trans (map_zero (radialRead L 0)).symm)

theorem special_eq (F G : planeGrading R n)
    (h : (transfer σ d).pullbackSections (upstairs W n) ⊤ (raised W F) =
      (transfer σ d).pullbackSections (upstairs W n) ⊤ (raised W G)) :
    MvPolynomial.map σ (value F) = MvPolynomial.map σ (value G) := by
  have e : raised W (F-G) = raised W F - raised W G := by
    rw [raised,map_sub,map_sub]; rfl
  have p := special_zero σ d (F-G) (by rw [e,map_sub,h,sub_self])
  rw [value,Submodule.coe_sub,map_sub,map_sub,sub_eq_zero] at p
  exact p

end
end EPI.Incidence.Coble.Hartogs
