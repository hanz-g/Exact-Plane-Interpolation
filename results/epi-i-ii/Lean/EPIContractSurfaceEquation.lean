import EPISpecializedSurfaceEquation

/-! Sections supported to given order along the exceptional locus have one plane equation
with the specified specialization. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPI.Incidence.Marked hiding X
open EPIPaperI.CriticalProjectiveX0WeightFrame
open ProjectiveMarks RadialChart BlowCenter BlowBase TwoWeights Bridge ReesChange
open Seam EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {R S : Type u} [CommRing R] [CommRing S] {W : Ten → Fin 2 → R}
variable {b : Ten → R × R} {a : Div}
variable [IsDomain S] (σ : R →+* S) (d : Separated (coordinates b))

theorem contract (G : planeGrading R a.1.toNat)
    (s : Γ(upstairs (coordinates b) a.1.toNat,⊤))
    (i : Ten → Fin 2) (ord : vanish a d i s)
    (red : (transfer σ d).pullbackSections (upstairs (coordinates b) a.1.toNat) ⊤ s =
      (transfer σ d).pullbackSections (upstairs (coordinates b) a.1.toNat) ⊤
        (raised (coordinates b) G)) :
    ∃ F : Bin R, F.totalDegree ≤ a.1.toNat ∧
      MvPolynomial.map σ F = MvPolynomial.map σ (value G) ∧ Smoothing.tests a b F = 0 := by
  obtain ⟨F,⟨rfl,t⟩,_⟩ := read_unique a d i s
  exact ⟨value F,(MvPolynomial.mem_restrictTotalDegree _ _ _).mp
    (homogeneousChartEquiv R a.1.toNat F).property,special_eq σ d F G red,t.mp ord⟩

end
end EPI.Incidence.Coble.Hartogs
