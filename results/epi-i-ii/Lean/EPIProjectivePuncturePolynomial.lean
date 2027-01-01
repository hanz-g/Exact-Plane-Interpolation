import EPIProjectivePuncture
import EPIPaperICriticalOriginalProperAmbientH0FatPointJets

/-! Read a bounded polynomial from an actual section off the moving grid. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameModule
open scoped AlgebraicGeometry
open Bridge EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIPaperI.CriticalProjectiveFormsFatPointJets
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R]
variable {ι : Type*} {T : Finset ι} {p q : ι → R} {V : (PlaneProj R).Opens} {d : ℕ}

abbrev coefficient (s : Γ(Twist R (d : ℤ),V)) :
    Γ(PlaneProj R,XZeroOpen R ⊓ V) :=
  xZeroCoordinateOn R d inf_le_left
    ((Twist R (d : ℤ)).presheaf.map (homOfLE inf_le_right).op s)

theorem full_value (r : AmbientTop R d) :
    xZeroCoordinateOn R d (le_refl (XZeroOpen R))
      ((Twist R (d : ℤ)).presheaf.map (homOfLE le_top).op r) =
        planeRing R (homogeneousChartEquiv R d ((originalAmbientFormsEquiv R d).symm r)).val := by
  obtain ⟨F,rfl⟩ := (originalAmbientFormsEquiv R d).surjective r
  rw [AddEquiv.symm_apply_apply,homogeneousChartEquiv_literal,plane_scalar]
  have e : (Twist R (d : ℤ)).presheaf.map (homOfLE (le_top : XZeroOpen R ≤ ⊤)).op
      (originalAmbientFormsEquiv R d F) = xZeroScalar R F • xZeroFrameOn R d (XZeroOpen R) :=
    restrict_homogeneous_eq_true_frame_smul R F
  rw [e,map_smul,xZeroCoordinateOn_frame,smul_eq_mul,mul_one]

theorem read (a : away 0 p T ≤ V) (b : away 1 q T ≤ V)
    (cover : XZeroOpen R ⊔ V = ⊤) (s : Γ(Twist R (d : ℤ),V)) :
    ∃! F : Bin R, F.totalDegree ≤ d ∧
      restr (show XZeroOpen R ⊓ V ≤ XZeroOpen R from inf_le_left) (planeRing R F) =
        coefficient s := by
  obtain ⟨r,hr,_⟩ := projective_extension a b cover d s
  let F := homogeneousChartEquiv R d ((originalAmbientFormsEquiv R d).symm r)
  let j : XZeroOpen R ⊓ V ≤ XZeroOpen R := inf_le_left
  have e : restr j (planeRing R F.val) = coefficient s := by
    dsimp only [F]
    rw [← full_value]
    unfold coefficient
    rw [← hr]
    refine (xZeroCoordinateOn_restrict R d (homOfLE j) j le_rfl _).symm.trans ?_
    congr 1
  refine ⟨F.val,⟨(MvPolynomial.mem_restrictTotalDegree _ _ _).mp F.property,e⟩,?_⟩
  intro G hG
  have i : away 0 p T ≤ XZeroOpen R ⊓ V :=
    le_inf ((PlaneProj R).basicOpen_le _) a
  have t := congrArg (restr i) (hG.2.trans e.symm)
  rw [chain,chain] at t
  let x := planeRing R (strip 0 p T)
  let _ := (plane_affine R).isLocalization_basicOpen x
  apply (planeRing R).injective
  exact inject (equiv_regular (planeRing R) (strip_regular 0 p T))
    Γ(PlaneProj R,(PlaneProj R).basicOpen x) t

end
end EPI.Incidence.Coble.Hartogs
