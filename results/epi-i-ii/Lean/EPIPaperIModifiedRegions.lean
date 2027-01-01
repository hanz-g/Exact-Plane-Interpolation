import EPIPaperIModifiedRoof

/-! The two explicit charts restrict to the given open by Cartesian base change. Both coefficient maps agree over the entire intersection. -/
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

abbrev region := pullback r.affine f.patch

abbrev toFace : region r f ⟶ SpecOf (Surface i S) := pullback.snd _ _

abbrev toOriginal : region r f ⟶ Y :=
  pullback.fst _ _ ≫ (J.comap p).blowupToBase

abbrev toModification : region r f ⟶ J.blowup :=
  pullback.fst _ _ ≫ r.ambient

theorem toModification_over :
    toModification r f ≫ J.blowupToBase = toOriginal r f ≫ p := by
  rw [toModification,Category.assoc,← r.down.w,toOriginal,Category.assoc]

theorem toFace_over :
    toFace r f ≫ faceMap S i = toOriginal r f ≫ q := by
  have w : f.patch ≫ contract (baseCentre S) = faceMap S i := f.patch_over
  rw [toFace,← w,← Category.assoc,← pullback.condition,Category.assoc,← r.across.w,
    toOriginal,Category.assoc]

instance open_toModification [IsOpenImmersion p] : IsOpenImmersion (toModification r f) := by
  unfold toModification
  infer_instance

instance open_toFace [IsOpenImmersion q] : IsOpenImmersion (toFace r f) := by
  unfold toFace
  infer_instance

theorem region_square :
    IsPullback (toFace r f) (toOriginal r f) (faceMap S i) q := by
  have w : f.patch ≫ contract (baseCentre S) = faceMap S i := f.patch_over
  have x := (IsPullback.of_hasPullback r.affine f.patch).flip.paste_vert r.across.flip
  rw [w] at x
  exact x

end
end EPI.Incidence.Coble.ModifiedChart
