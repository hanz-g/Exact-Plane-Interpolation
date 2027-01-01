import EPI.SeamCrossingLocalization

/-! Checking equality of ideal sheaves on neighbourhoods in either direction along an open immersion. -/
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
variable {X Y : Scheme.{u}}

def EqualNear (I J : X.IdealSheafData) (x : X) :=
  ∃ (T : Scheme.{u}) (g : T ⟶ X) (_ : IsOpenImmersion g),
    x ∈ Set.range g ∧ I.comap g = J.comap g

theorem restrict (I J : X.IdealSheafData) (j : Y ⟶ X) [IsOpenImmersion j] (y : Y) :
    EqualNear I J (j y) ↔ EqualNear (I.comap j) (J.comap j) y := by
  constructor
  · rintro ⟨Z,i,a,t,e⟩
    refine ⟨_,pullback.fst j i,inferInstance,?_,?_⟩
    · rw [BlowCenter.over_range (IsPullback.of_hasPullback j i).flip]
      exact t
    rw [← comap_comp,← comap_comp,pullback.condition,comap_comp,comap_comp,e]
  rintro ⟨Z,i,a,⟨z,rfl⟩,e⟩
  exact ⟨Z,i ≫ j,inferInstance,⟨z,rfl⟩,by rw [comap_comp,comap_comp,e]⟩

theorem outside_both {I J : X.IdealSheafData} {x : X}
    (p : x ∉ I.support) (q : x ∉ J.support) : EqualNear I J x := by
  let U : X.Opens := I.support.compl ⊓ J.support.compl
  refine ⟨_,U.ι,inferInstance,⟨⟨x,p,q⟩,rfl⟩,?_⟩
  have l : I.comap U.ι = ⊤ := by
    rw [comap_eq_top_iff]
    exact top_unique fun y _ => y.2.1
  have r : J.comap U.ι = ⊤ := by
    rw [comap_eq_top_iff]
    exact top_unique fun y _ => y.2.2
  exact l.trans r.symm

end
end EPI.Incidence.Coble.Crossing
