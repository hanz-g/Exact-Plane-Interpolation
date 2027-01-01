import EPIActualSurfaceScalars
import EPIHomogeneousDualKernel

/-! The first-order plane criterion is equivalent to a genuine section
on the moving blowup, tested along the marked exceptional thickenings. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open ProjectiveMarks BlowCenter BlowBase AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {w : Motion K} {a : Div} {f : Bin K}

variable {n : ℕ} {W : Ten → Fin 2 → D K}

theorem central_iff (d : Separated W) (F G : planeGrading (D K) n) :
    (transfer (residue K) d).pullbackSections (upstairs W n) ⊤ (raised W F) =
      (transfer (residue K) d).pullbackSections (upstairs W n) ⊤ (raised W G) ↔
    MvPolynomial.map (residue K) (value F) = MvPolynomial.map (residue K) (value G) := by
  refine ⟨special_eq (residue K) d F G,?_⟩
  intro u
  obtain ⟨H,h⟩ := eps_difference F G u
  have z := special_multiple (residue K) d (eps (1 : K)) rfl H
  rw [← h] at z
  have e : raised W (F-G) = raised W F - raised W G := by
    rw [raised,map_sub,map_sub]; rfl
  unfold pullTop at z
  rw [e,map_sub] at z
  apply sub_eq_zero.mp
  exact z

theorem surface_iff (e : Function.Injective v) (hf : f ∈ sections v a)
    (G : planeGrading (D K) a.1.toNat)
    (hG : MvPolynomial.map (residue K) (value G) = f)
    (i : Ten → Fin 2) :
    Normal.Lift v a f w ↔ ∃ s : Γ(upstairs (marks v w) a.1.toNat,⊤),
      vanish a (separate_motion e w) i s ∧
      (transfer (residue K) (separate_motion e w)).pullbackSections
        (upstairs (marks v w) a.1.toNat) ⊤ s =
      (transfer (residue K) (separate_motion e w)).pullbackSections
        (upstairs (marks v w) a.1.toNat) ⊤ (raised (marks v w) G) := by
  refine ⟨?_,fun ⟨s,k,r⟩ => surface_lift e G hG s i k r⟩
  intro h
  obtain ⟨P,d,r,t⟩ := (plane_lift_iff hf).mpr h
  obtain ⟨F,k⟩ := (homogeneousChartEquiv (D K) a.1.toNat).surjective
    ⟨P,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr d⟩
  have b : value F = P := congrArg Subtype.val k
  refine ⟨raised _ F,(vanish_iff a _ i F).mpr ?_,(central_iff _ F G).mpr ?_⟩
  · rwa [b]
  · rw [b,r,hG]

end
end EPI.Incidence.Coble.Hartogs
