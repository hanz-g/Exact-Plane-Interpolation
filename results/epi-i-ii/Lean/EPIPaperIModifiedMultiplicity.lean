import EPIPaperIModifiedCover

/-! The total divisor has the stated exceptional multiplicity and the scheme-theoretic strict transform as residual on both charts. -/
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

variable {J D : X₀.IdealSheafData} {p : Y ⟶ X₀} {q : Y ⟶ SpecOf (Plane K)}
variable (r : Roof J (baseCentre S) p q) (f : Square S i)

abbrev exceptional (J : X₀.IdealSheafData) := J.comap J.blowupToBase
abbrev residual (J D : X₀.IdealSheafData) := (J.blowupMap D.subschemeι).ker

theorem factor_on_region [IsLocallyNoetherian X₀] [IsOpenImmersion p] [IsOpenImmersion q]
    (a : Entire S) (u : J.comap p = (sheaf (baseCentre S)).comap q)
    (w : D.comap p = (principal (whole S)).comap q) :
    (D.comap J.blowupToBase).comap (toModification r f) =
      (exceptional J ^ m * residual J D).comap (toModification r f) := by
  have j : (exceptional J).comap (toModification r f) = (principal (rad S i)).comap (toFace r f) := by
    rw [exceptional,← comap_comp,toModification_over,comap_comp J]
    have e : (sheaf (baseCentre S)).comap (faceMap S i) = principal (rad S i) :=
      centre_principal a i
    rw [← e,← comap_comp (sheaf _),toFace_over,comap_comp (sheaf _)]
    exact congrArg (fun M : Y.IdealSheafData => M.comap (toOriginal r f)) u
  rw [comap_mul,comap_pow,j,residual,on_region r f a u w,closed_face a,
    ← comap_pow,← comap_mul,← ExceptionalWeight.power,← ExceptionalWeight.product,
    ← factor_face,← comap_comp (principal _),toFace_over,← comap_comp,toModification_over,
    comap_comp D,w,← comap_comp (principal _)]

end
end EPI.Incidence.Coble.ModifiedChart
