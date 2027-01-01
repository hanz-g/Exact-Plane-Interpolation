import EPIPaperICommonLiftPatchAtMark

/-! A single affine part of an integral curve meets an affine neighborhood taken from any panel. -/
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
variable {R : Type u} [CommRing R] {d : ℕ}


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
variable {K : Type u} [Field K] {v : Ten → K × K} {b : Ten → R × R}
  {A D₀ : Div} {F : Bin K} {w : TestRow A → K}

variable {S : MarkedFibre v b} {C : Realized K (strict v A)}

variable (X : EquationData S C F w)
  {T : Thickening (parameter b S.e) (Thickening.central S.g)}
  {e : strict v A ≅ (pullback S.g).obj (strict b A)}
  {hp : T.p = Thickening.quotient S.g}
  (M : Presentation C S.g T (markedLine S.sep A) e hp (S.line A))
  (a : Div) {P : Panel b}

variable (B : Front S C) [IsIntegral (Surface (coordinates v))]


open TopologicalSpace
variable {Y Z : Scheme.{u}} {g : Z ⟶ Y} {U V : Y.Opens} (r : Region g U)

theorem Region.around [IsIntegral Z] (n : Nonempty r.domain) {x : Z} (h : g x ∈ V) :
    ∃ s : Region g V, x ∈ s.domain ∧ Nonempty (Meet r s) := by
  obtain ⟨W,w,xw,t⟩ := Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens
    (show x ∈ g ⁻¹ᵁ V from h)
  let s : Region g V := ⟨W,w,t⟩
  obtain ⟨u⟩ := n
  obtain ⟨y,z⟩ := nonempty_preirreducible_inter r.domain.isOpen W.isOpen
    ⟨u.val,u.property⟩ ⟨x,xw⟩
  obtain ⟨D,d,yd,k⟩ := Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens
    (show y ∈ r.domain ⊓ W from z)
  exact ⟨s,xw,⟨D,d,⟨⟨y,yd⟩⟩,homOfLE (k.trans inf_le_left),homOfLE (k.trans inf_le_right)⟩⟩

theorem panel_cover (h : Separated (coordinates b)) (x : Surface (coordinates b)) :
    (∃ (m : Fin 3) (V : (Surface (coordinates b)).Opens),
      V ≤ down (coordinates b) ⁻¹ᵁ face R m ∧
      V ≤ down (coordinates b) ⁻¹ᵁ outside (coordinates b) ∧ x ∈ V) ∨
      ∃ (j : Ten) (L : ProjectiveMarks.Window (coordinates b) j) (m : Fin 2),
        x ∈ (disc h L m).val := by
  rcases RadialChart.covering h (chooseAll h) x with a|⟨j,m,k⟩
  · obtain ⟨m,y,z⟩ := ProjCoordinates.covered (n:=2) (R:=R) (down (coordinates b) x)
    have t : down (coordinates b) x ∈ face R m := by
      have u : down (coordinates b) x ∈ (ProjCoordinates.inclusion R m).opensRange := ⟨y,z⟩
      rw [ProjCoordinates.inclusion_range] at u
      exact u
    refine Or.inl ⟨m,_,inf_le_left,inf_le_right,t,?_⟩
    rw [← plain_range]
    exact a
  obtain ⟨z,rfl⟩ := k
  exact Or.inr ⟨j,chooseAll h j,m,full (RadialChart.entry h (chooseAll h j) m) (show z ∈ ⊤ from trivial)⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
