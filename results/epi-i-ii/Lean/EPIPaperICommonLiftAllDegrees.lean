import EPIPaperICommonLiftRadiusCoordinates

/-! One family of frames for all central and auxiliary twists. -/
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
variable {b : Ten → R × R} {j : Ten}
 (h : Separated (coordinates b)) (L : ProjectiveMarks.Window (coordinates b) j) (i : Fin 2)


structure Panel (b : Ten → R × R) where
  domain : (Surface (coordinates b)).Opens
  coord : Fin 3
  inside : domain ≤ down (coordinates b) ⁻¹ᵁ face R coord
  scale : Div → Γ(Surface (coordinates b),domain)
  line : ∀ a, LineFrame (strict b a) domain
  record : ∀ a, (forget b a).app domain (line a).section₀ =
    scale a • ((coordinateFrame R coord a.1.toNat).over (down (coordinates b)) inside).section₀

def ordinary (m : Fin 3) {U : (Surface (coordinates b)).Opens}
    (q : U ≤ down (coordinates b) ⁻¹ᵁ face R m)
    (t : U ≤ down (coordinates b) ⁻¹ᵁ outside (coordinates b)) : Panel b where
  domain := U
  coord := m
  inside := q
  scale _ := 1
  line a := (on_unmarked h a t ((coordinateFrame R m a.1.toNat).over (down (coordinates b)) q)).choose
  record a := (on_unmarked h a t
    ((coordinateFrame R m a.1.toNat).over (down (coordinates b)) q)).choose_spec.trans
      (one_smul _ _).symm

def exceptionalPanel : Panel b where
  domain := (disc h L i).val
  coord := 0
  inside := in_front h L i
  scale a := radiusRing h L i (MvPolynomial.X 0 ^ ordersOf a j)
  line a := (on_radius h a L i
    ((coordinateFrame R 0 a.1.toNat).over (down (coordinates b)) (in_front h L i))).choose
  record a := (on_radius h a L i
    ((coordinateFrame R 0 a.1.toNat).over (down (coordinates b)) (in_front h L i))).choose_spec.trans
    (congrArg (fun r : Γ(Surface (coordinates b),(disc h L i).val) => r • _)
      (congrArg (writeRing (RadialChart.entry h L i)) (map_pow (restrictRing L i)
        (MvPolynomial.X 0) (ordersOf a j)).symm))

end
end EPI.Incidence.Coble.TwoWeights.Lift
