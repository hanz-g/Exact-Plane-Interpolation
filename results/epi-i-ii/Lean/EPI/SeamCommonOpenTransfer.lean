import EPI.SeamIntegralFiberResult

/-! Moving an open curve chart across two ambient opens with identical pulled-back ideals. -/
namespace EPI.Incidence.Coble.CommonOpen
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
open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet Image
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.JacobianOpen
open EPI.Incidence.Coble.PlaneOverlap
open EPI.Incidence.Coble.ExceptionalLine
variable {S X Y U : Scheme.{u}}

theorem transfer (I : X.IdealSheafData) (J : Y.IdealSheafData)
    (p : U ⟶ X) (q : U ⟶ Y) [IsOpenImmersion p] [IsOpenImmersion q]
    (h : I.comap p = J.comap q)
    (s : S ⟶ I.subscheme) [IsOpenImmersion s]
    (o : Set.range (s ≫ I.subschemeι) ⊆ Set.range p) :
    ∃ (t : S ⟶ J.subscheme) (u : S ⟶ U),
      IsOpenImmersion t ∧ u ≫ p = s ≫ I.subschemeι ∧ u ≫ q = t ≫ J.subschemeι := by
  let m := (I.comap p).subschemeι
  have a : I.subschemeι.ker.comap p = m.ker := by rw [ker_subschemeι];exact (ker_subschemeι _).symm
  have b : J.subschemeι.ker.comap q = m.ker := by rw [ker_subschemeι,← h];exact (ker_subschemeι _).symm
  let i := overlay m p I.subschemeι a
  let j := overlay m q J.subschemeι b
  have d : Set.range s ⊆ Set.range i := by
    rw [show Set.range i = _ from overlay_range _ _ _ a]
    rintro _ ⟨z,rfl⟩
    exact o ⟨z,rfl⟩
  let l := IsOpenImmersion.lift i s d
  have r : l ≫ i = s := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (l ≫ i) := by rw [r];infer_instance
  have : IsOpenImmersion l := IsOpenImmersion.of_comp _ i
  refine ⟨l ≫ j,l ≫ m,inferInstance,?_,?_⟩
  · rw [Category.assoc,← overlay_fac m p I.subschemeι a,← Category.assoc]
    exact congrArg (fun f => f ≫ I.subschemeι) r
  rw [Category.assoc,Category.assoc]
  exact congrArg (l ≫ ·) (overlay_fac m q J.subschemeι b).symm

end
end EPI.Incidence.Coble.CommonOpen
