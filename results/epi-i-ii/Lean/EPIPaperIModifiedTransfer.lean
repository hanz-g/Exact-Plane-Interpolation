import EPIPaperIModifiedRecognize
import EPIPaperIModifiedSpec

/-! Recognition after arbitrary simultaneous restriction, without choosing an affine trivialization on the restricted open. -/
namespace EPI.Incidence.Coble.ModifiedChart
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open Polynomial
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A : Type u} [CommRing A] {x y : A} {I : Ideal A}

open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.Saturation
open EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec contract Rees)
open Scheme.IdealSheafData
variable {X₀ Y Z : Scheme.{u}}

theorem transfer [IsLocallyNoetherian X₀] (I D : X₀.IdealSheafData)
    (g : Z ⟶ I.blowup) [Flat g] (k : Z ⟶ SpecOf (Surface i S)) [Flat k]
    (a : Entire S)
    (u : I.comap (g ≫ I.blowupToBase) = (sheaf (baseCentre S)).comap (k ≫ faceMap S i))
    (v : D.comap (g ≫ I.blowupToBase) = (principal (whole S)).comap (k ≫ faceMap S i)) :
    (I.blowupMap D.subschemeι).ker.comap g = (slice S i).ker.comap k := by
  rw [closed_face a i]
  apply recognize I D g k _ _ m (cancels a i)
  · rw [u,comap_comp,show faceMap S i = PlaneBase.ofRing (onSurface S i) from rfl,centre_principal a]
  · rw [v,comap_comp,factor_face]

end
end EPI.Incidence.Coble.ModifiedChart
