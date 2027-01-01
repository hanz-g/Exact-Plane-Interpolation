import EPI.SeamIntegralFiberPlane
import EPIPaperICommonLiftMotionRow

/-! The two readings of one first-order motion work uniformly for every pair of twists. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R]


open Copies (SpecOf)
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
open RadialChart (radius restrictRing RingOf)

open BlowBase EPI.ActualNormalConnecting
open Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open EPI.PolynomialJet
attribute [local instance] Hartogs.over
attribute [local instance 2100] Field.toCommRing

open EPI.ActualNormalConnecting.Realized
open CentralJets
open EPI.ExtRow
open TauCeti.AlgebraicGeometry (InvertibleSheaf)

attribute [local instance 2600] markedRing
open TangentBase
variable {K : Type u} [Field K] {v : Ten → K × K}
variable {G : Family v R} {ρ : Reduction G.b G.σ v} (P : ∀ w, TangentBase.Slice G ρ w)
variable {A A' : Div} {f s : Bin K} {C : Realized K (strict v A)}
  {C' : Realized K (strict v A')}

open Cusp


def Reading (i : Function.Injective v) (C : Realized K (strict v A))
    (C' : Realized K (strict v A')) (a : Actual v A f) (s : Bin K) (U : Coker v A)
    (u : C.group) : Prop :=
  ∃ r, classOfRow v A r = U ∧
    ∃ L : ∀ D T : Div, Disk.PlaneAtlas i C C' a D T s r,
      ∀ D T, C.cls (L D T).model = u


theorem from_presentations [Infinite K] {b : Ten → R × R} (S : MarkedFibre v b)
    {a : Actual v A f} {U : Coker v A} {u : C.group}
    (T : Thickening (parameter b S.e) (Thickening.central S.g)) (hp : T.p = Thickening.quotient S.g)
    (p : Prime f) (m : MeetsAway C C') (c' : (planeEquiv S.distinct A' C'.section₀).val = s)
    (o : ∃ r, classOfRow v A r = U ∧ Nonempty (EquationData S C f r))
    (b₀ : ∀ d, ∃ (e : strict v A ≅ (pullback S.g).obj (strict b A))
      (M : Presentation C S.g T (markedLine S.sep A) e hp d), C.cls M.row = u) :
    Reading S.distinct C C' a s U u := by
  obtain ⟨r,h,⟨X⟩⟩ := o
  obtain ⟨_,M,z⟩ := b₀ (S.line A)
  obtain ⟨L,g⟩ := build_atlas X M p m c'
  exact ⟨r,h,L,fun D T => (congrArg C.cls (g D T)).trans z⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
