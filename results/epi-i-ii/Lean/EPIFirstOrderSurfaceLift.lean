import EPIContractSurfaceEquation

/-! From an actual surface section with the required exceptional orders
and the actual central value to the first-order lifting predicate. -/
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

abbrev marks (v : Ten → K × K) (w : Motion K) := coordinates (movingSites v w)

theorem surface_lift (e : Function.Injective v)
    (G : planeGrading (D K) a.1.toNat)
    (hG : MvPolynomial.map (residue K) (value G) = f)
    (s : Γ(upstairs (marks v w) a.1.toNat,⊤))
    (i : Ten → Fin 2) (ord : vanish a (separate_motion e w) i s)
    (red : (transfer (residue K) (separate_motion e w)).pullbackSections (upstairs (marks v w) a.1.toNat) ⊤ s =
      (transfer (residue K) (separate_motion e w)).pullbackSections (upstairs (marks v w) a.1.toNat) ⊤ (raised (marks v w) G)) :
    Normal.Lift v a f w := by
  apply PlaneLift.lift
  obtain ⟨F,hF,hF₀,t⟩ := contract (residue K) (separate_motion e w) G s i ord red
  exact ⟨F,hF,hF₀.trans hG,t⟩

theorem constant_form {n : ℕ} (h : f.totalDegree ≤ n) :
    ∃ G : planeGrading (D K) n,
      value G = MvPolynomial.map (liftK K) f ∧ MvPolynomial.map (residue K) (value G) = f := by
  have hF : (MvPolynomial.map (liftK K) f).totalDegree ≤ n :=
    by simpa only [deformEquation,map_zero,mul_zero,add_zero] using
      deform_degree h (show (0 : Bin K).totalDegree ≤ n by simp)
  obtain ⟨G,e⟩ := (homogeneousChartEquiv (D K) n).surjective
    ⟨_,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hF⟩
  have u : value G = MvPolynomial.map (liftK K) f := congrArg Subtype.val e
  refine ⟨G,u,?_⟩
  rw [u]
  ext b
  rw [MvPolynomial.coeff_map,MvPolynomial.coeff_map]
  rfl

end
end EPI.Incidence.Coble.Hartogs
