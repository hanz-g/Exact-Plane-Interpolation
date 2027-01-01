import EPIPaperIModifiedTransfer

/-! For an open subset of the surface carrying the indicated centre, its blowup compares to the global modification and to the affine Rees Proj by open Cartesian squares. -/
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

structure Roof (J : X₀.IdealSheafData) (B : Ideal A) (p : Y ⟶ X₀)
    (q : Y ⟶ SpecOf A) where
  ambient : (J.comap p).blowup ⟶ J.blowup
  affine : (J.comap p).blowup ⟶ Rees B
  down : IsPullback (J.comap p).blowupToBase ambient p J.blowupToBase
  across : IsPullback (J.comap p).blowupToBase affine q (contract B)

variable {p : Y ⟶ X₀} {q : Y ⟶ SpecOf A}

theorem roof (J : X₀.IdealSheafData) (B : Ideal A) [Flat p] [Flat q]
    (h : J.comap p = (sheaf B).comap q) :
    Nonempty (Roof J B p q) := by
  have w : IsPullback (sheaf B).blowupToBase (BlowCenter.reesIso B).inv
      (𝟙 (SpecOf A)) (contract B) := IsPullback.of_vert_isIso
        ⟨(Category.comp_id _).trans (BlowCenter.rees_over B).symm⟩
  have u := ((sheaf B).isPullback_blowupMapOfEq_of_flat h).paste_vert w
  rw [Category.comp_id] at u
  exact ⟨⟨J.blowupMap p,_,J.isPullback_blowupMap_of_flat p,u⟩⟩

variable {J : X₀.IdealSheafData} {B : Ideal A} (r : Roof J B p q)
instance Roof.ambient_open [IsOpenImmersion p] : IsOpenImmersion r.ambient :=
  BlowCenter.open_of_square r.down
instance Roof.affine_open [IsOpenImmersion q] : IsOpenImmersion r.affine :=
  BlowCenter.open_of_square r.across

end
end EPI.Incidence.Coble.ModifiedChart
