import EPIPaperICommonFastRankEuler093

/-! I, §6. Dense open conditions on all ten extension parameters. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open Finset Module
universe u
variable {D : Div} {P : Powers} {z : ℚ}

section
/-! Intersections of dense opens with fixed determinant and distinguished direction. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse
open EPI.ActualNormalConnecting
open Filter Topology BiranII BinaryFrame Disk Branch CentralJets
open EPI.MovingZero EPI.Incidence.Image
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
attribute [local instance] Hartogs.over overClosed BinaryFrame.row_coherent
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
variable {A : MarkedRows v f s} {Q O : Fin 2 → K}
open LineExtension TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.SectionCurve
attribute [local instance] cohomologyBaseModule
attribute [local instance 2100] AffineParameters.zariski
variable {X : Scheme.{u}} [X.Over (Spec (.of K))] {M : InvertibleSheaf X}
    {I : X.IdealSheafData} {o : SpecOf K ⟶ X} {F G : LineExtension.Rows M → Prop}

/-- A nonempty Zariski open in *any* linear coordinates on the ten
extension parameters.  All rows in each class have to pass the test. -/
def GeneralRows (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (M : InvertibleSheaf X) (F : LineExtension.Rows M → Prop) : Prop :=
  Nonempty ((Fin 10 → K) ≃ₗ[K] Cohomology M.dual.obj 1) ∧
  ∀ E : (Fin 10 → K) ≃ₗ[K] Cohomology M.dual.obj 1,
    ∃ U : Set (Fin 10 → K), IsOpen U ∧ U.Nonempty ∧ Dense U ∧
      ∀ t ∈ U, (∃ R : LineExtension.Rows M, poleRowClass M R = E t) ∧
        ∀ R : LineExtension.Rows M, poleRowClass M R = E t → F R

theorem GeneralRows.exists_row (h : GeneralRows K M F) : ∃ R, F R := by
  obtain ⟨⟨E⟩,g⟩ := h
  obtain ⟨U,_,⟨t,e⟩,_,r⟩ := g E
  obtain ⟨⟨R,b⟩,d⟩ := r t e
  exact ⟨R,d R b⟩

theorem GeneralRows.mono (h : GeneralRows K M F) (e : ∀ R, F R → G R) :
    GeneralRows K M G := by
  refine ⟨h.1,fun E => ?_⟩
  obtain ⟨U,a,n,d,r⟩ := h.2 E
  exact ⟨U,a,n,d,fun t k => ⟨(r t k).1,fun R u => e R ((r t k).2 R u)⟩⟩

theorem GeneralRows.and [Infinite K] (h : GeneralRows K M F) (g : GeneralRows K M G) :
    GeneralRows K M (fun R => F R ∧ G R) := by
  refine ⟨h.1,fun E => ?_⟩
  obtain ⟨U,a,n,_,r⟩ := h.2 E
  obtain ⟨V,b,m,_,s⟩ := g.2 E
  have c := AffineParameters.meet a b n m
  exact ⟨U ∩ V,a.inter b,c,AffineParameters.dense (a.inter b) c,
    fun t k => ⟨(r t k.1).1,fun R u => ⟨(r t k.1).2 R u,(s t k.2).2 R u⟩⟩⟩

theorem generally_moving (h : GeneralExtension K M I o) :
    GeneralRows K M (MovingRow K M I o) := by
  refine ⟨h.coordinates,fun E => ?_⟩
  obtain ⟨a,b,d⟩ := h.good E
  refine ⟨{t | movingClass K M I o.ker (E t)},a,b,d,fun t e => ⟨h.realizes _,?_⟩⟩
  intro R u
  apply (h.representative R).mp
  rw [u]
  exact e
end

section
/-! An attained upper bound holds on a dense open in the whole extension space. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse
open EPI.ActualNormalConnecting
open Filter Topology BiranII BinaryFrame Disk Branch CentralJets
open EPI.MovingZero EPI.Incidence.Image
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
attribute [local instance] Hartogs.over overClosed BinaryFrame.row_coherent
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
variable {A : MarkedRows v f s} {Q O : Fin 2 → K}
open LineExtension TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.SectionCurve
attribute [local instance] cohomologyBaseModule
attribute [local instance 2100] AffineParameters.zariski
variable {X : Scheme.{u}} [X.Over (Spec (.of K))] {M : InvertibleSheaf X}
    {I : X.IdealSheafData} {o : SpecOf K ⟶ X} {F G : LineExtension.Rows M → Prop}
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [Infinite K]
  {p : SpecOf K ⟶ X}
attribute [local instance] row_quasi

theorem generally_bounded (h : GeneralExtension K M I o)
    (hp : p ≫ X ↘ Spec (.of K) = 𝟙 _) (g : CurveEuler.HasGenus (X ↘ Spec (.of K)) 2)
    (d : M.eulerDegree K = 9) (J : X.IdealSheafData) (L : InvertibleSheaf X)
    (w : ℕ → ℕ) (m : ℕ) (u : Monotone w) (B : ℕ → Prop) (a : Antitone B)
    (e : ∃ R : LineExtension.Rows M, B (weightedDim K M J L w m R)) :
    GeneralRows K M (fun R => B (weightedDim K M J L w m R)) := by
  obtain ⟨R,r⟩ := e
  refine ⟨h.coordinates,fun E => ?_⟩
  let U := {t | boundedClass K M J L w m B (E t)}
  have i : IsOpen U := boundedClass.degreeNine J L w m p hp g d u a E.toLinearMap
  have n : U.Nonempty := ⟨E.symm (poleRowClass M R),R,(E.apply_symm_apply _).symm,r⟩
  refine ⟨U,i,n,AffineParameters.dense i n,fun t k => ⟨h.realizes _,?_⟩⟩
  intro S y
  apply (bounded_iff K J L w m B S).mp
  rw [y]
  exact k

theorem generally_vanish (h : GeneralExtension K M I o)
    (hp : p ≫ X ↘ Spec (.of K) = 𝟙 _) (g : CurveEuler.HasGenus (X ↘ Spec (.of K)) 2)
    (d : M.eulerDegree K = 9) (J : X.IdealSheafData) (L : InvertibleSheaf X)
    (w : ℕ → ℕ) (m : ℕ) (u : Monotone w)
    (e : ∃ R : LineExtension.Rows M, BinaryFrame.weighted R.i R.p J w m L.obj = ⊥) :
    GeneralRows K M (fun R => BinaryFrame.weighted R.i R.p J w m L.obj = ⊥) := by
  obtain ⟨R,r⟩ := e
  have a : Antitone (fun n : ℕ => n = 0) := by
    intro x y t
    change y = 0 → x = 0
    omega
  exact (generally_bounded h hp g d J L w m u _ a
    ⟨R,(weighted_zero K J L w m R).mpr r⟩).mono (fun S => (weighted_zero K J L w m S).mp)
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
