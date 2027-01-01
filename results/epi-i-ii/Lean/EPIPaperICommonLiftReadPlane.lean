import EPIPaperICommonLiftPlaneRepresentative

/-! One fixed frame reads every section of the auxiliary strict line, with no positivity assumption. -/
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
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)
  {b : Ten → R × R} (σ : R →+* K) (τ : K →+* R) (u : σ.comp τ = RingHom.id K)

variable (h : Separated (coordinates b))
  (g : Surface (coordinates v) ⟶ Surface (coordinates b))
  (p : down (coordinates v) ≫ planeMap σ = g ≫ down (coordinates b))
  {a : Div} (k : strict v a ≅ (pullback g).obj (strict b a))
  (y : k.hom ≫ (pullback g).map (forget b a) =
    forget v a ≫ (raisedIso σ g p a.1.toNat).inv)
  {U : (Surface (coordinates b)).Opens}
  (q : U ≤ down (coordinates b) ⁻¹ᵁ face R 0)
  (t : U ≤ down (coordinates b) ⁻¹ᵁ outside (coordinates b))
  {Z : Scheme.{u}} (j : Z ⟶ Surface (coordinates v)) {V : Z.Opens}
  (l : V ≤ (j ≫ g) ⁻¹ᵁ U)


def reference : LineFrame ((pullback j).obj (strict v a)) V :=
  transport g k j l ((ordinary h 0 q t).line a)

include y u in
theorem read_plane (s : Γ(strict v a,⊤)) :
    (reference h g k q t j l).read (j.pullbackSections (strict v a) ⊤ s) =
      atOpen (j ≫ g) l (affineRing (down (coordinates b)) q
        (MvPolynomial.map τ (planeEquiv i a s).val)) := by
  obtain ⟨H,Hv,Hf⟩ := global_lift i σ τ u s
  let E := ordinary_eq h H 0 0 q t
  have r := E.specializes σ g p k y (map_zero g.appTop.hom) Hf
  rw [← Hv]
  exact read_transport g k j l ((ordinary h 0 q t).line a) r _ (ordinary_value h q t H 0)

end
end EPI.Incidence.Coble.TwoWeights.Lift
