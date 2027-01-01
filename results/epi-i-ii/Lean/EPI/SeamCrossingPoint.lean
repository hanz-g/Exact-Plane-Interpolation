import EPI.SeamCrossingSquare

/-! Both projections of the fibre product recover the specified ordinary point over the field. -/
namespace EPI.Incidence.Coble.Crossing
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
open EPI.Incidence.Coble.MarkedMeet
variable {K : Type u} [Field K] {v : Ten → K × K} {a b : Div}
variable {f g : Bin K} {z : Fin 2 → K}
def One (v : Ten → K × K) (m : ℕ) (f : Bin K) (n : ℕ) (g : Bin K) (z : Fin 2 → K) : Prop :=
  let I := FiberEquation.curve v m f
  let J := FiberEquation.curve v n g
  ∃ t : SpecOf K ⟶ general v, IsClosedImmersion t ∧ t ≫ down (coordsOf v) = markedPoint z ∧
    t ≫ family (coordsOf v) = 𝟙 _ ∧ I ⊔ J = t.ker ∧
    ∃ w : SpecOf K ≅ pullback I.subschemeι J.subschemeι,
      w.hom ≫ pullback.fst _ _ ≫ I.subschemeι = t ∧
      w.hom ≫ pullback.snd _ _ ≫ J.subschemeι = t

theorem one [IsAlgClosed K] (d : Separated (coordsOf v)) (p : Actual v a f)
    (q : Actual v b g) (h : Single v a b f g z) :
    One v a.1.toNat f b.1.toNat g z := by
  have e := ideal_eq d p q h
  unfold intersection at e
  obtain ⟨l,r,t,u,s⟩ := meet_square _ _ _ e
  exact ⟨sectionAt d h,inferInstance,section_down d h,section_family d h,e,s.isoPullback,
    by rw [← Category.assoc,s.isoPullback_hom_fst,t],
    by rw [← Category.assoc,s.isoPullback_hom_snd,u]⟩

end
end EPI.Incidence.Coble.Crossing
