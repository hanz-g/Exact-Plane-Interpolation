import EPIPaperIModifiedRegions

/-! Scheme-level comparison of a strict transform with the explicit two-equation chart on the entire overlap. -/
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

section
variable {B T H : Scheme.{u}} {c : T ⟶ H} {l : Y ⟶ X₀}
    {g : B ⟶ X₀} {k : B ⟶ H}

theorem same_cut [IsClosedImmersion c] [IsClosedImmersion l]
    (e : l.ker.comap g = c.ker.comap k) :
    ∃ j, IsPullback (pullback.fst k c) j g l := by
  have w : (pullback.fst g l).ker = (pullback.fst k c).ker := by
    rw [ker_fst_of_isClosedImmersion,ker_fst_of_isClosedImmersion,e]
  let u := IsClosedImmersion.lift (pullback.fst g l) (pullback.fst k c) w.le
  have a : u ≫ pullback.fst g l = pullback.fst k c := IsClosedImmersion.lift_fac _ _ _
  refine ⟨u ≫ pullback.snd g l,isPullback_of_isClosedImmersion _ _ _ _ ?_
    (by rw [ker_fst_of_isClosedImmersion,e])⟩
  rw [Category.assoc,← pullback.condition,← Category.assoc,a]
end

variable [IsLocallyNoetherian X₀] [IsOpenImmersion p] [IsOpenImmersion q]

theorem on_region (a : Entire S)
    (u : J.comap p = (sheaf (baseCentre S)).comap q)
    (w : D.comap p = (principal (whole S)).comap q) :
    (J.blowupMap D.subschemeι).ker.comap (toModification r f) =
      (slice S i).ker.comap (toFace r f) := by
  apply transfer _ _ _ _ a
  · rw [toModification_over,toFace_over,comap_comp J,comap_comp (sheaf _)]
    exact congrArg (fun M : Y.IdealSheafData => M.comap (toOriginal r f)) u
  · rw [toModification_over,toFace_over,comap_comp D,comap_comp (principal _)]
    exact congrArg (fun M : Y.IdealSheafData => M.comap (toOriginal r f)) w

abbrev sectionRegion := pullback (toFace r f) (slice S i)
abbrev toCurve : sectionRegion r f ⟶ SpecOf (Curve S i) := pullback.snd _ _

theorem section_square (a : Entire S)
    (u : J.comap p = (sheaf (baseCentre S)).comap q)
    (w : D.comap p = (principal (whole S)).comap q) :
    ∃ j, IsPullback (pullback.fst (toFace r f) (slice S i))
      j (toModification r f) (J.blowupMap D.subschemeι) := by
  have := J.isClosedImmersion_blowupMap D.subschemeι
  exact same_cut (on_region r f a u w)

end
end EPI.Incidence.Coble.ModifiedChart
