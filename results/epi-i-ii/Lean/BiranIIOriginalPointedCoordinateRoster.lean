import BiranIIOriginalPointedCoordinateGraph

/-! Consume the actual finite ordered coordinate roster, not a family of
unlabelled pointed schemes. Every projection to an original coordinate
chart keeps both its entire graph arrow and its selected original point. -/
namespace BiranII.OriginalPointedCoordinateRoster
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.PointedEtaleGraphRoster BiranII.OriginalPointedCoordinateGraph
set_option autoImplicit false
noncomputable section
universe u

variable {k : Type u} [Field k] {n : ℕ}
variable (A : Fin n → Type u) [∀ j, CommRing (A j)] [∀ j, Algebra k (A j)]
variable (coord : ∀ j, MvPolynomial (Fin 2) k →ₐ[k] A j)
variable (evalAtMark : ∀ j, A j →ₐ[k] k) (direction : Fin n → Fin 2 → k)
variable (atOrigin : ∀ j (axis : Fin 2), evalAtMark j (coord j (MvPolynomial.X axis)) = 0)
variable [∀ j, Etale (Spec.map (CommRingCat.ofHom (coord j).toRingHom))]

def originalInverseGraphRoster (j : Fin n) :
    PointedEtaleOver (parameterZero (k := k)) :=
  pointedOriginalCoordinateGraph (coord j) (evalAtMark j) (direction j) (atOrigin j)

local notation "F" => originalInverseGraphRoster A coord evalAtMark direction atOrigin
local notation "G" => fun j => coordinateGraph (direction j)

def originalCommonCoordinateRoster : CommonPointedEtale (parameterZero (k := k)) (F) :=
  commonPointedEtale parameterZero n (F)

local notation "P" => originalCommonCoordinateRoster A coord evalAtMark direction atOrigin

def originalCommonToCoordinateChart (j : Fin n) :
    (P).cover.obj ⟶ Spec (.of (A j)) :=
  (P).projection j ≫ pullback.fst (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord j)))) (G j)

theorem original_common_parameter_point_over_zero :
    (P).cover.point ≫ (P).cover.base = parameterZero :=
  (P).cover.point_over

theorem original_common_projection_whole_coordinate_graph (j : Fin n) :
    originalCommonToCoordinateChart A coord evalAtMark direction atOrigin j ≫
        Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord j))) =
      (P).cover.base ≫ G j := by
  let p := (P).projection j
  let e := Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord j)))
  let g := G j
  let a := pullback.fst e g
  let b := pullback.snd e g
  have hGraph : a ≫ e = b ≫ g := pullback.condition
  have hBase : p ≫ b = (P).cover.base :=
    common_pointed_etale_has_original_projection parameterZero n (F) j
  change (p ≫ a) ≫ e = (P).cover.base ≫ g
  exact (Category.assoc p a e).trans ((congrArg (p ≫ ·) hGraph).trans
    ((Category.assoc p b g).symm.trans (congrArg (· ≫ g) hBase)))

theorem original_common_projection_selected_coordinate_point (j : Fin n) :
    (P).cover.point ≫ originalCommonToCoordinateChart A coord evalAtMark direction atOrigin j =
      Spec.map (CommRingCat.ofHom (evalAtMark j).toRingHom) := by
  let o := (P).cover.point
  let p := (P).projection j
  let a := pullback.fst (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord j)))) (G j)
  have hPoint : o ≫ p = ((F) j).point :=
    common_pointed_etale_preserves_original_point parameterZero n (F) j
  have hChart : ((F) j).point ≫ a = Spec.map (CommRingCat.ofHom (evalAtMark j).toRingHom) :=
    pointed_original_coordinate_graph_to_labeled_point
      (coord j) (evalAtMark j) (direction j) (atOrigin j)
  change o ≫ (p ≫ a) = Spec.map (CommRingCat.ofHom (evalAtMark j).toRingHom)
  exact (Category.assoc o p a).symm.trans ((congrArg (· ≫ a) hPoint).trans hChart)

end
end BiranII.OriginalPointedCoordinateRoster
