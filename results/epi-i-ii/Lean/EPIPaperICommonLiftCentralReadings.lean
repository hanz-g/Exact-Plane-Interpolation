import EPIPaperICommonLiftCentralAtlas
import EPIPaperICommonLiftAllTwists
import EPIPaperICommonLiftMotionComparison
import EPIPaperICommonLiftVelocityReading

/-! The chosen velocity readings use canonical frames on the central fibre -/

/-! The presentations for a given class carry their canonical overlap data in every twist -/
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

def FixedReading (i : Function.Injective v) (C : Realized K (strict v A))
    (C' : Realized K (strict v A')) (a : Actual v A f) (s : Bin K) (U : Coker v A)
    (u : C.group) : Prop :=
  ∃ r, classOfRow v A r = U ∧
    ∃ L : ∀ D T : Div, Disk.PlaneAtlas i C C' a D T s r,
      ∀ D T, C.cls (L D T).model = u ∧ CentralAtlas (L D T)


theorem fixed_presentations [Infinite K] {b : Ten → R × R} (S : MarkedFibre v b)
    {a : Actual v A f} {U : Coker v A} {u : C.group}
    (T : Thickening (parameter b S.e) (Thickening.central S.g)) (hp : T.p = Thickening.quotient S.g)
    (p : Prime f) (m : MeetsAway C C') (c' : (planeEquiv S.distinct A' C'.section₀).val = s)
    (o : ∃ r, classOfRow v A r = U ∧ Nonempty (EquationData S C f r))
    (b₀ : ∀ d, ∃ (e : strict v A ≅ (pullback S.g).obj (strict b A))
      (M : Presentation C S.g T (markedLine S.sep A) e hp d), C.cls M.row = u) :
    FixedReading S.distinct C C' a s U u := by
  obtain ⟨r,h,⟨X⟩⟩ := o
  obtain ⟨_,M,z⟩ := b₀ (S.line A)
  have := CentreCohomology.integral (separate S.distinct)
  have := integral_actual S.distinct a C p
  obtain ⟨B,l,y⟩ := m.locate S
  have t := B.complete X C' c' p (SectionCurve.actual_ideal S.distinct a C) l y
  exact ⟨r,h,fun D H => B.plane_atlas X M D C' s t H,fun D _ =>
    ⟨z,B.central X M D t⟩⟩

variable {u₀ : C.group} {U : Coker v A}

def ReadsFixedModel (b : Ten → R × R) (σ : R →+* K) (x : R)
    (i : Function.Injective v) (C : Realized K (strict v A))
    (C' : Realized K (strict v A')) (a : Actual v A f) (s : Bin K)
    (U : Coker v A) : Prop :=
  ∀ (h : Separated (Hartogs.coordinates b))
    (j : Surface (Hartogs.coordinates v) ⟶ Surface (Hartogs.coordinates b)),
    down (Hartogs.coordinates v) ≫ planeMap σ = j ≫ down (Hartogs.coordinates b) →
    ∀ (ε : Γ(Surface (Hartogs.coordinates b),⊤)), ε = parameter b x →
    ∀ (T : Thickening ε (Thickening.central j)) (hp : T.p = Thickening.quotient j)
      (u : C.group), (∀ t, ∃ (e : strict v A ≅ (pullback j).obj (strict b A))
      (M : Presentation C j T (markedLine h A) e hp t), C.cls M.row = u) →
    FixedReading i C C' a s U u

theorem reads_fixed_moving [Infinite K] (w : Motion K) (i : Function.Injective v)
    (a : Actual v A f) (p : Prime f) (m : MeetsAway C C')
    (c : (planeEquiv i A C.section₀).val = f) (c' : (planeEquiv i A' C'.section₀).val = s) :
    ReadsFixedModel (movingSites v w) (residue K) DualNumber.eps i C C' a s
      (differential v A f w) := by
  intro h j d ε hε T hp u t
  subst ε
  let z := Thickening.central_zero j T
  exact fixed_presentations (over_motion w i j d z) T hp p m c'
    (motion_data w i j d z a c) t

end
end EPI.Incidence.Coble.TwoWeights.Lift

/-! All central frames for a simultaneous slice come from the original plane system -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
open TangentBase
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open Transverse EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open PlaneBase BlowBase BlowCenter
open EPI.ExtRow EPI.ExtRow.Thickening
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

variable {R : Type u} [CommRing R]
variable {F : TangentBase.Family v R} {A : Reduction F.b F.σ v} (P : ∀ w, TangentBase.Slice F A w)

open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
attribute [local instance] Hartogs.over


open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)

open CentralJets Cusp Seam Bridge Smoothing EPI.PolynomialJet

theorem fixed_velocity [Infinite K] {a b : Div} {f s : Bin K}
    (C : Realized K (strict v a)) (B : Realized K (strict v b)) (u : Actual v a f)
    (p : Prime f) (m : MeetsAway C B)
    (c : (planeEquiv F.distinct a C.section₀).val = f)
    (c' : (planeEquiv F.distinct b B.section₀).val = s)
    (L : LiftedLine (fun w => (P w).model.direction) (strict v a))
    (h : ∀ w, L.N w = markedLine (separate_motion F.distinct w) a) (w : Motion K) :
    FixedReading F.distinct C B u s (differential v a f w)
      (familyClass (fun w => (P w).model.direction) L C w) := by
  have y : ReadsFixedModel (movingSites v w) (residue K) DualNumber.eps F.distinct C B u s
      (differential v a f w) := reads_fixed_moving w F.distinct u p m c c'
  exact y (separate_motion F.distinct w) (P w).model.j (P w).centralPlane
    (Thickening.parameterOn K (BlowCenter.family (TangentBase.first v w))) rfl
    (P w).model.T (P w).model.hp _ (realize_velocity (a:=a) P C w L (h w))

end
end EPI.Incidence.Coble.TwoWeights.Lift
