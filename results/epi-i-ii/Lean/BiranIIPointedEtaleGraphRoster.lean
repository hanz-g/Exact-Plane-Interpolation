import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Actual pullbacks of pointed étale charts and their finite common
parameter scheme. The genuine input morphisms are retained in every
projection and in the common distinguished point. -/
namespace BiranII.PointedEtaleGraphRoster
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe u

structure PointedEtaleOver {K T : Scheme.{u}} (o : K ⟶ T) where
  obj : Scheme.{u}
  base : obj ⟶ T
  point : K ⟶ obj
  point_over : point ≫ base = o
  etale : Etale base
  separated : IsSeparated base

variable {K T U M : Scheme.{u}} (o : K ⟶ T)

def pointedInverseGraph
    (e : U ⟶ M) [Etale e] [IsSeparated e] (g : T ⟶ M)
    (p : K ⟶ U) (hp : p ≫ e = o ≫ g) : PointedEtaleOver o where
  obj := pullback e g
  base := pullback.snd e g
  point := pullback.lift p o hp
  point_over := pullback.lift_snd _ _ _
  etale := inferInstance
  separated := inferInstance

theorem pointed_inverse_graph_to_original_point
    (e : U ⟶ M) [Etale e] [IsSeparated e] (g : T ⟶ M)
    (p : K ⟶ U) (hp : p ≫ e = o ≫ g) :
    (pointedInverseGraph o e g p hp).point ≫ pullback.fst e g = p :=
  pullback.lift_fst _ _ _

theorem pointed_inverse_graph_to_original_map
    (e : U ⟶ M) [Etale e] [IsSeparated e] (g : T ⟶ M)
    (p : K ⟶ U) (hp : p ≫ e = o ≫ g) :
    IsPullback (pullback.fst e g) (pointedInverseGraph o e g p hp).base e g :=
  IsPullback.of_hasPullback e g

def trivialPointedEtale : PointedEtaleOver o where
  obj := T
  base := 𝟙 T
  point := o
  point_over := Category.comp_id o
  etale := inferInstance
  separated := inferInstance

private theorem join_point_commutes (A B : PointedEtaleOver o) :
    A.point ≫ A.base = B.point ≫ B.base :=
  A.point_over.trans B.point_over.symm

def joinPointedEtale (A B : PointedEtaleOver o) : PointedEtaleOver o := by
  let _ : Etale A.base := A.etale
  let _ : Etale B.base := B.etale
  let _ : IsSeparated A.base := A.separated
  let _ : IsSeparated B.base := B.separated
  exact
    { obj := pullback A.base B.base
      base := pullback.snd A.base B.base ≫ B.base
      point := pullback.lift A.point B.point (join_point_commutes o A B)
      point_over := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ B.base) (pullback.lift_snd _ _ _)).trans B.point_over)
      etale := inferInstance
      separated := inferInstance }

private theorem joined_point_to_left (A B : PointedEtaleOver o) :
    (joinPointedEtale o A B).point ≫ pullback.fst A.base B.base = A.point :=
  pullback.lift_fst _ _ _

private theorem joined_point_to_right (A B : PointedEtaleOver o) :
    (joinPointedEtale o A B).point ≫ pullback.snd A.base B.base = B.point :=
  pullback.lift_snd _ _ _

structure CommonPointedEtale {n : ℕ} (F : Fin n → PointedEtaleOver o) where
  cover : PointedEtaleOver o
  projection : ∀ j, cover.obj ⟶ (F j).obj
  projection_over : ∀ j, projection j ≫ (F j).base = cover.base
  point_projection : ∀ j, cover.point ≫ projection j = (F j).point

private def attachHead {n : ℕ} (F : Fin (n + 1) → PointedEtaleOver o)
    (L : CommonPointedEtale o (fun j : Fin n => F j.succ)) : CommonPointedEtale o F := by
  let A := F 0
  let B := L.cover
  let X := joinPointedEtale o A B
  let l : X.obj ⟶ A.obj := pullback.fst A.base B.base
  let r : X.obj ⟶ B.obj := pullback.snd A.base B.base
  let proj (j : Fin (n + 1)) : X.obj ⟶ (F j).obj :=
    Fin.cases l (fun i => r ≫ L.projection i) j
  refine ⟨X, proj, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [proj, Fin.cases_zero] using (show l ≫ A.base = X.base from pullback.condition)
    · have hi : (r ≫ L.projection i) ≫ (F i.succ).base = X.base :=
        (Category.assoc _ _ _).trans (congrArg (r ≫ ·) (L.projection_over i))
      simpa only [proj, Fin.cases_succ] using hi
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [proj, Fin.cases_zero] using (joined_point_to_left o A B)
    · have hi : X.point ≫ (r ≫ L.projection i) = (F i.succ).point :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ L.projection i) (joined_point_to_right o A B)).trans
            (L.point_projection i))
      simpa only [proj, Fin.cases_succ] using hi

def commonPointedEtale (basePoint : K ⟶ T) :
    (n : ℕ) → (F : Fin n → PointedEtaleOver basePoint) → CommonPointedEtale basePoint F
  | 0, _ => ⟨trivialPointedEtale basePoint, (fun j => Fin.elim0 j),
      (fun j => Fin.elim0 j), (fun j => Fin.elim0 j)⟩
  | n + 1, F => attachHead basePoint F
      (commonPointedEtale basePoint n (fun j => F j.succ))

theorem common_pointed_etale_has_original_projection
    (n : ℕ) (F : Fin n → PointedEtaleOver o) (j : Fin n) :
    (commonPointedEtale o n F).projection j ≫ (F j).base =
      (commonPointedEtale o n F).cover.base :=
  (commonPointedEtale o n F).projection_over j

theorem common_pointed_etale_preserves_original_point
    (n : ℕ) (F : Fin n → PointedEtaleOver o) (j : Fin n) :
    (commonPointedEtale o n F).cover.point ≫ (commonPointedEtale o n F).projection j =
      (F j).point :=
  (commonPointedEtale o n F).point_projection j

end
end BiranII.PointedEtaleGraphRoster
