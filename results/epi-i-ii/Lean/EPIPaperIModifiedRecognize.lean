import EPIPaperIModifiedResult
import EPIPaperIBlowupOverlap

/-! A flat chart on which both the exceptional ideal and the total divisor have their prescribed forms recovers the scheme-theoretic proper transform. -/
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

theorem recognize [IsNoetherianRing A] [IsLocallyNoetherian X₀] (I D : X₀.IdealSheafData)
    (g : Z ⟶ I.blowup) [Flat g] (k : Z ⟶ SpecOf A) [Flat k]
    (a b : A) (n : ℕ) (c : Cancels a b)
    (u : I.comap (g ≫ I.blowupToBase) = (principal a).comap k)
    (v : D.comap (g ≫ I.blowupToBase) = (principal (a ^ n * b)).comap k) :
    (I.blowupMap D.subschemeι).ker.comap g = (principal b).comap k := by
  have := LocallyOfFiniteType.isLocallyNoetherian I.blowupToBase
  have w : (I.blowupMap D.subschemeι).ker =
      close (D.comap I.blowupToBase) (I.comap I.blowupToBase).support.compl :=
    ker_blowupMap_subschemeι_eq_map_comap _ _
  rw [w,flat_open,← compl_support_comap,← comap_comp,← comap_comp,v,u,
    compl_support_comap,← flat_open,principal_closure c]

end
end EPI.Incidence.Coble.ModifiedChart
