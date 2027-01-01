import BiranIIOriginalPointedCoordinateRosterGamma

namespace BiranII.OriginalCommonPointNormalizedReadback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.PointedEtaleGraphRoster BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalPointedCoordinateRoster BiranII.OriginalPointedCoordinateRosterGamma
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem normalized_readback_recovers_arrow
    {R : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R) :
    X.toSpecΓ ≫ Spec.map (originalRosterSpecTopReadback f) = f := by
  let i := (Scheme.ΓSpecIso R).inv
  change X.toSpecΓ ≫ Spec.map (i ≫ f.appTop) = f
  exact (congrArg (X.toSpecΓ ≫ ·) (Spec.map_comp i f.appTop)).trans
    ((Category.assoc X.toSpecΓ (Spec.map f.appTop) (Spec.map i)).symm.trans
      ((congrArg (· ≫ Spec.map i) (Scheme.toSpecΓ_naturality f).symm).trans
        ((Category.assoc f (Spec R).toSpecΓ (Spec.map i)).trans
          ((congrArg (f ≫ ·) (toSpecΓ_SpecMap_ΓSpecIso_inv R)).trans (Category.comp_id f)))))

variable {k : Type u} [Field k] {n : ℕ}
variable (A : Fin n → Type u) [∀ j, CommRing (A j)] [∀ j, Algebra k (A j)]
variable (coord : ∀ j, MvPolynomial (Fin 2) k →ₐ[k] A j)
variable (rho : ∀ j, A j →ₐ[k] k) (direction : Fin n → Fin 2 → k)
variable (atOrigin : ∀ j (axis : Fin 2), rho j (coord j (MvPolynomial.X axis)) = 0)
variable [∀ j, Etale (Spec.map (CommRingCat.ofHom (coord j).toRingHom))]

local notation "P" => originalCommonCoordinateRoster A coord rho direction atOrigin
private abbrev sameCommonScheme : Scheme.{u} := (P).cover.obj
local notation "S" => sameCommonScheme A coord rho direction atOrigin
local notation "ac" => originalCommonChartCoeff A coord rho direction atOrigin

def originalCommonPointCoeff : Γ(S, ⊤) →+* k :=
  (Spec.preimage ((P).cover.point ≫ (P).cover.obj.toSpecΓ)).hom

theorem actual_common_point_reads_original_mark (j : Fin n) :
    (originalCommonPointCoeff A coord rho direction atOrigin).comp (ac j) =
      (rho j).toRingHom := by
  let a := originalCommonToCoordinateChart A coord rho direction atOrigin j
  let e := originalRosterSpecTopReadback a
  let p := (P).cover.point
  let X := (P).cover.obj
  let r := Spec.preimage (p ≫ X.toSpecΓ)
  let c := CommRingCat.ofHom (rho j).toRingHom
  have hr : Spec.map r = p ≫ X.toSpecΓ := Spec.map_preimage _
  have hm : e ≫ r = c := Spec.map_injective <|
    (Spec.map_comp e r).trans ((congrArg (· ≫ Spec.map e) hr).trans
      ((Category.assoc p X.toSpecΓ (Spec.map e)).trans
        ((congrArg (p ≫ ·) (normalized_readback_recovers_arrow a)).trans
          (original_common_projection_selected_coordinate_point A coord rho direction atOrigin j))))
  exact congrArg (fun z : CommRingCat.of (A j) ⟶ CommRingCat.of k => z.hom) hm

end
end BiranII.OriginalCommonPointNormalizedReadback
