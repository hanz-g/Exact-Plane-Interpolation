import BiranIIOriginalAffinePointedEtaleCommonBase
import BiranIIOriginalPointedCoordinateGraph
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! On the very same affine chart of the common pointed etale pullback, compute the actual ring maps from the original coordinate branches and selected point. -/
namespace BiranII.OriginalAffinePointedCoordinateGraphRingRoster
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.PointedEtaleGraphRoster BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalAffinePointedEtaleCommonBase
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] (n : ℕ)
variable (A : Fin n → Type u) [∀ a, CommRing (A a)] [∀ a, Algebra k (A a)]
variable (coord : ∀ a, MvPolynomial (Fin 2) k →ₐ[k] A a)
variable (rho : ∀ a, A a →ₐ[k] k) (dir : Fin n → Fin 2 → k)
variable (hzero : ∀ a j, rho a (coord a (MvPolynomial.X j)) = 0)
variable [hEta : ∀ a, Etale (Spec.map (CommRingCat.ofHom (coord a).toRingHom))]

theorem actual_pointed_coordinate_common_affine_ring_roster :
    let o := parameterZero (k := k)
    let F (a : Fin n) : PointedEtaleOver o :=
      let _ : Etale (Spec.map (CommRingCat.ofHom (coord a).toRingHom)) := hEta a
      pointedOriginalCoordinateGraph (coord a) (rho a) (dir a) (hzero a)
    let C := commonPointedEtale o n F
    ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ C.cover.obj)
      (z : Spec (CommRingCat.of k) ⟶ Spec R),
      IsOpenImmersion j ∧ z ≫ j = C.cover.point ∧
      let β : CommRingCat.of (Polynomial k) ⟶ R := Spec.preimage (j ≫ C.cover.base)
      let r : R ⟶ CommRingCat.of k := Spec.preimage z
      let b (a : Fin n) : CommRingCat.of (A a) ⟶ R :=
        Spec.preimage ((j ≫ C.projection a) ≫
          pullback.fst (Spec.map (CommRingCat.ofHom (coord a).toRingHom)) (coordinateGraph (dir a)))
      Etale (Spec.map β) ∧
      β ≫ r = CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)) ∧
      (∀ a, CommRingCat.ofHom (coord a).toRingHom ≫ b a =
        CommRingCat.ofHom (coordinateGraphRing (dir a)) ≫ β) ∧
      ∀ a, b a ≫ r = CommRingCat.ofHom (rho a).toRingHom := by
  intro o F C
  obtain ⟨R,j,z,hj,hz,hEt,hBasePoint,hProj,hPoint⟩ :=
    actual_common_pointed_etale_affine_base o n F
  refine ⟨R,j,z,hj,hz,?_⟩
  intro β r b
  have hβ : Spec.map β = j ≫ C.cover.base := Spec.map_preimage _
  have hr : Spec.map r = z := Spec.map_preimage _
  refine ⟨hβ.symm ▸ hEt,?_,?_,?_⟩
  · apply Spec.map_injective
    rw [Spec.map_comp,hr,hβ]
    exact hBasePoint
  · intro a
    let e := Spec.map (CommRingCat.ofHom (coord a).toRingHom)
    let g := coordinateGraph (dir a)
    have hb : Spec.map (b a) = (j ≫ C.projection a) ≫ pullback.fst e g :=
      Spec.map_preimage _
    have hpa : (j ≫ C.projection a) ≫ pullback.snd e g = j ≫ C.cover.base := hProj a
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_comp,hb,hβ]
    let f : Spec (CommRingCat.of R) ⟶ pullback e g := j ≫ C.projection a
    change (f ≫ pullback.fst e g) ≫ e = (j ≫ C.cover.base) ≫ g
    have hpb : pullback.fst e g ≫ e = pullback.snd e g ≫ g := pullback.condition
    calc
      _ = f ≫ (pullback.fst e g ≫ e) := Category.assoc _ _ _
      _ = f ≫ (pullback.snd e g ≫ g) :=
        congrArg (fun h => f ≫ h) hpb
      _ = (f ≫ pullback.snd e g) ≫ g := (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun h => h ≫ g) hpa
  · intro a
    let e := Spec.map (CommRingCat.ofHom (coord a).toRingHom)
    let g := coordinateGraph (dir a)
    have hb : Spec.map (b a) = (j ≫ C.projection a) ≫ pullback.fst e g :=
      Spec.map_preimage _
    apply Spec.map_injective
    rw [Spec.map_comp,hr,hb]
    calc
      _ = (z ≫ (j ≫ C.projection a)) ≫ pullback.fst e g :=
        (Category.assoc _ _ _).symm
      _ = (F a).point ≫ pullback.fst e g :=
        congrArg (fun f => f ≫ pullback.fst e g) (hPoint a)
      _ = _ := pointed_original_coordinate_graph_to_labeled_point
        (coord a) (rho a) (dir a) (hzero a)
end
end BiranII.OriginalAffinePointedCoordinateGraphRingRoster
