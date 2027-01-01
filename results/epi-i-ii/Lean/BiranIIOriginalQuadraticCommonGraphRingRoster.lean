import BiranIIOriginalAffinePointedEtaleCommonBase
import BiranIIOriginalPointedCoordinateGraph
import BiranIIOriginalPointedEtaleParameterReadback
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! The same actual pointed étale common graph, permitting prescribed
quadratic displacements. Original centered charts and selected points
are unchanged. The new normalized ratio is literally q+t b, with
residue q. No second-blowup or very-general assertion is made here. -/
namespace BiranII.OriginalQuadraticCommonGraphRingRoster
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.PointedEtaleGraphRoster BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalAffinePointedEtaleCommonBase BiranII.OriginalPointedEtaleParameterReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k]

def quadraticCoordinateGraphRing (q b : Fin 2 → k) :
    MvPolynomial (Fin 2) k →+* Polynomial k :=
  (MvPolynomial.aeval
    (fun a => Polynomial.X * (Polynomial.C (q a) + Polynomial.X * Polynomial.C (b a)))).toRingHom

theorem quadratic_coordinate_graph_ring_X (q b : Fin 2 → k) (j : Fin 2) :
    quadraticCoordinateGraphRing q b (MvPolynomial.X j) =
      Polynomial.X * (Polynomial.C (q j) + Polynomial.X * Polynomial.C (b j)) :=
  MvPolynomial.aeval_X _ _

def quadraticCoordinateGraph (q b : Fin 2 → k) :
    Spec (.of (Polynomial k)) ⟶ Spec (.of (MvPolynomial (Fin 2) k)) :=
  Spec.map (CommRingCat.ofHom (quadraticCoordinateGraphRing q b))

variable {B : Type u} [CommRing B] [Algebra k B]

private theorem quadratic_pointed_ring_comp
    (coord : MvPolynomial (Fin 2) k →ₐ[k] B) (rho : B →ₐ[k] k)
    (q b : Fin 2 → k) (hz : ∀ j, rho (coord (MvPolynomial.X j)) = 0) :
    rho.toRingHom.comp coord.toRingHom =
      (Polynomial.evalRingHom (0 : k)).comp (quadraticCoordinateGraphRing q b) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change rho (coord (MvPolynomial.C c)) =
      Polynomial.eval 0 (quadraticCoordinateGraphRing q b (MvPolynomial.C c))
    have hc : quadraticCoordinateGraphRing q b (MvPolynomial.C c) = Polynomial.C c :=
      MvPolynomial.aeval_C _ _
    have hC : coord (MvPolynomial.C c) = algebraMap k B c := coord.commutes c
    have hR : rho (algebraMap k B c) = c := rho.commutes c
    rw [hC, hR, hc, Polynomial.eval_C]
  · intro j
    change rho (coord (MvPolynomial.X j)) =
      Polynomial.eval 0 (quadraticCoordinateGraphRing q b (MvPolynomial.X j))
    rw [hz j, quadratic_coordinate_graph_ring_X, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]

theorem actual_original_quadratic_coordinate_graph_at_zero
    (coord : MvPolynomial (Fin 2) k →ₐ[k] B) (rho : B →ₐ[k] k)
    (q b : Fin 2 → k) (hz : ∀ j, rho (coord (MvPolynomial.X j)) = 0) :
    Spec.map (CommRingCat.ofHom rho.toRingHom) ≫ Spec.map (CommRingCat.ofHom coord.toRingHom) =
      parameterZero ≫ quadraticCoordinateGraph q b := by
  calc
    _ = Spec.map (CommRingCat.ofHom (rho.toRingHom.comp coord.toRingHom)) :=
      (Spec.map_comp (CommRingCat.ofHom coord.toRingHom) (CommRingCat.ofHom rho.toRingHom)).symm
    _ = Spec.map (CommRingCat.ofHom
          ((Polynomial.evalRingHom (0 : k)).comp (quadraticCoordinateGraphRing q b))) :=
      congrArg (fun e : MvPolynomial (Fin 2) k →+* k => Spec.map (CommRingCat.ofHom e))
        (quadratic_pointed_ring_comp coord rho q b hz)
    _ = _ := Spec.map_comp (CommRingCat.ofHom (quadraticCoordinateGraphRing q b))
      (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))

def pointedQuadraticCoordinateGraph
    (coord : MvPolynomial (Fin 2) k →ₐ[k] B) (rho : B →ₐ[k] k)
    (q b : Fin 2 → k) (hz : ∀ j, rho (coord (MvPolynomial.X j)) = 0)
    [Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))] :
    PointedEtaleOver (parameterZero (k := k)) :=
  pointedInverseGraph parameterZero (Spec.map (CommRingCat.ofHom coord.toRingHom))
    (quadraticCoordinateGraph q b) (Spec.map (CommRingCat.ofHom rho.toRingHom))
    (actual_original_quadratic_coordinate_graph_at_zero coord rho q b hz)

theorem actual_original_pointed_quadratic_graph_to_label
    (coord : MvPolynomial (Fin 2) k →ₐ[k] B) (rho : B →ₐ[k] k)
    (q b : Fin 2 → k) (hz : ∀ j, rho (coord (MvPolynomial.X j)) = 0)
    [Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))] :
    (pointedQuadraticCoordinateGraph coord rho q b hz).point ≫
      pullback.fst (Spec.map (CommRingCat.ofHom coord.toRingHom)) (quadraticCoordinateGraph q b) =
        Spec.map (CommRingCat.ofHom rho.toRingHom) :=
  pointed_inverse_graph_to_original_point parameterZero (Spec.map (CommRingCat.ofHom coord.toRingHom))
    (quadraticCoordinateGraph q b) (Spec.map (CommRingCat.ofHom rho.toRingHom))
    (actual_original_quadratic_coordinate_graph_at_zero coord rho q b hz)

variable {ι : Type w} [Fintype ι]
variable (A : ι → Type u) [∀ a, CommRing (A a)] [∀ a, Algebra k (A a)]
variable (coord : ∀ a, MvPolynomial (Fin 2) k →ₐ[k] A a)
variable (rho : ∀ a, A a →ₐ[k] k) (dir drift : ι → Fin 2 → k)
variable (hzero : ∀ a j, rho a (coord a (MvPolynomial.X j)) = 0)
variable [hEta : ∀ a, Etale (Spec.map (CommRingCat.ofHom (coord a).toRingHom))]
theorem actual_original_quadratic_common_affine_ring_roster :
    let n := Fintype.card ι
    let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
    let o := parameterZero (k := k)
    let F (a : Fin n) : PointedEtaleOver o :=
      let _ : Etale (Spec.map (CommRingCat.ofHom (coord (e a)).toRingHom)) := hEta (e a)
      pointedQuadraticCoordinateGraph (coord (e a)) (rho (e a)) (dir (e a)) (drift (e a)) (hzero (e a))
    let C := commonPointedEtale o n F
    ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ C.cover.obj)
      (z : Spec (CommRingCat.of k) ⟶ Spec R),
      IsOpenImmersion j ∧ z ≫ j = C.cover.point ∧
      let β : CommRingCat.of (Polynomial k) ⟶ R := Spec.preimage (j ≫ C.cover.base)
      let r : R ⟶ CommRingCat.of k := Spec.preimage z
      let bF (a : Fin n) : CommRingCat.of (A (e a)) ⟶ R :=
        Spec.preimage ((j ≫ C.projection a) ≫
          pullback.fst (Spec.map (CommRingCat.ofHom (coord (e a)).toRingHom))
            (quadraticCoordinateGraph (dir (e a)) (drift (e a))))
      let _ : Algebra k R := (β.hom.comp Polynomial.C).toAlgebra
      let t : R := β.hom Polynomial.X
      Etale (Spec.map β) ∧
      β ≫ r = CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)) ∧
      IsLeftRegular t ∧ r.hom t = 0 ∧ (∀ c : k, r.hom (algebraMap k R c) = c) ∧
      ∃ b : ∀ a : ι, A a →ₐ[k] R,
        (∀ a : Fin n, (b (e a)).toRingHom = (bF a).hom) ∧
        (∀ a : ι, r.hom.comp (b a).toRingHom = (rho a).toRingHom) ∧
        (∀ a j, b a (coord a (MvPolynomial.X j)) =
          t * (algebraMap k R (dir a j) + t * algebraMap k R (drift a j))) ∧
        ∀ a j, r.hom (algebraMap k R (dir a j) + t * algebraMap k R (drift a j)) = dir a j := by
  intro n e o F C
  let _ : ∀ a : Fin n, Etale (Spec.map (CommRingCat.ofHom (coord (e a)).toRingHom)) :=
    fun a => hEta (e a)
  obtain ⟨R,j,z,hj,hz,hEt,hBasePoint,hProj,hPoint⟩ :=
    actual_common_pointed_etale_affine_base o n F
  refine ⟨R,j,z,hj,hz,?_⟩
  intro β r bF inst t
  let _ : Algebra k R := inst
  have hβ : Spec.map β = j ≫ C.cover.base := Spec.map_preimage _
  have hr : Spec.map r = z := Spec.map_preimage _
  have hEtβ : Etale (Spec.map β) := hβ.symm ▸ hEt
  have hβr : β ≫ r = CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)) := by
    apply Spec.map_injective
    rw [Spec.map_comp,hr,hβ]
    exact hBasePoint
  have hCompF (a : Fin n) :
      CommRingCat.ofHom (coord (e a)).toRingHom ≫ bF a =
        CommRingCat.ofHom (quadraticCoordinateGraphRing (dir (e a)) (drift (e a))) ≫ β := by
    let c := Spec.map (CommRingCat.ofHom (coord (e a)).toRingHom)
    let g := quadraticCoordinateGraph (dir (e a)) (drift (e a))
    have hb : Spec.map (bF a) = (j ≫ C.projection a) ≫ pullback.fst c g :=
      Spec.map_preimage _
    have hpa : (j ≫ C.projection a) ≫ pullback.snd c g = j ≫ C.cover.base := hProj a
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_comp,hb,hβ]
    let f : Spec R ⟶ pullback c g := j ≫ C.projection a
    change (f ≫ pullback.fst c g) ≫ c = (j ≫ C.cover.base) ≫ g
    have hpb : pullback.fst c g ≫ c = pullback.snd c g ≫ g := pullback.condition
    calc
      _ = f ≫ (pullback.fst c g ≫ c) := Category.assoc _ _ _
      _ = f ≫ (pullback.snd c g ≫ g) := congrArg (fun h => f ≫ h) hpb
      _ = (f ≫ pullback.snd c g) ≫ g := (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun h => h ≫ g) hpa
  have hLabelF (a : Fin n) : bF a ≫ r = CommRingCat.ofHom (rho (e a)).toRingHom := by
    let c := Spec.map (CommRingCat.ofHom (coord (e a)).toRingHom)
    let g := quadraticCoordinateGraph (dir (e a)) (drift (e a))
    have hb : Spec.map (bF a) = (j ≫ C.projection a) ≫ pullback.fst c g :=
      Spec.map_preimage _
    apply Spec.map_injective
    rw [Spec.map_comp,hr,hb]
    calc
      _ = (z ≫ (j ≫ C.projection a)) ≫ pullback.fst c g :=
        (Category.assoc _ _ _).symm
      _ = (F a).point ≫ pullback.fst c g :=
        congrArg (fun f => f ≫ pullback.fst c g) (hPoint a)
      _ = _ := actual_original_pointed_quadratic_graph_to_label
        (coord (e a)) (rho (e a)) (dir (e a)) (drift (e a)) (hzero (e a))
  let b0 := Equiv.piCongrLeft (fun a : ι => CommRingCat.of (A a) ⟶ R) e bF
  have hb0 (a : Fin n) : b0 (e a) = bF a :=
    Equiv.piCongrLeft_apply_apply (fun a : ι => CommRingCat.of (A a) ⟶ R) e bF a
  have hComp (a : ι) : (b0 a).hom.comp (coord a).toRingHom =
      β.hom.comp (quadraticCoordinateGraphRing (dir a) (drift a)) := by
    obtain ⟨i,rfl⟩ := e.surjective a
    rw [hb0 i]
    exact RingHom.ext (ConcreteCategory.congr_hom (hCompF i))
  have hLabel (a : ι) : r.hom.comp (b0 a).hom = (rho a).toRingHom := by
    obtain ⟨i,rfl⟩ := e.surjective a
    rw [hb0 i]
    exact RingHom.ext (ConcreteCategory.congr_hom (hLabelF i))
  have hβrr : r.hom.comp β.hom = Polynomial.evalRingHom (0 : k) :=
    RingHom.ext (ConcreteCategory.congr_hom hβr)
  obtain ⟨_hRead,hReg,_hZero,hResidue⟩ :=
    actual_etale_polynomial_parameter_readback β.hom hEtβ r.hom hβrr
  have ht0 : r.hom t = 0 := by
    have h := congrArg (fun f : Polynomial k →+* k => f Polynomial.X) hβrr
    change r.hom t = Polynomial.eval 0 Polynomial.X at h
    simpa only [Polynomial.eval_X] using h
  have hScalar (a : ι) (c : k) : (b0 a).hom (algebraMap k (A a) c) = algebraMap k R c := by
    have h := congrArg (fun f : MvPolynomial (Fin 2) k →+* R => f (MvPolynomial.C c)) (hComp a)
    change (b0 a).hom (coord a (MvPolynomial.C c)) =
      β.hom (quadraticCoordinateGraphRing (dir a) (drift a) (MvPolynomial.C c)) at h
    have hC : quadraticCoordinateGraphRing (dir a) (drift a) (MvPolynomial.C c) = Polynomial.C c :=
      MvPolynomial.aeval_C _ _
    have hCoordC : coord a (MvPolynomial.C c) = algebraMap k (A a) c := (coord a).commutes c
    rw [hCoordC,hC] at h
    exact h
  let b (a : ι) : A a →ₐ[k] R := { (b0 a).hom with commutes' := hScalar a }
  have hAxes (a : ι) (i : Fin 2) : b a (coord a (MvPolynomial.X i)) =
      t * (algebraMap k R (dir a i) + t * algebraMap k R (drift a i)) := by
    have h := congrArg (fun f : MvPolynomial (Fin 2) k →+* R => f (MvPolynomial.X i)) (hComp a)
    change (b0 a).hom (coord a (MvPolynomial.X i)) =
      β.hom (quadraticCoordinateGraphRing (dir a) (drift a) (MvPolynomial.X i)) at h
    rw [quadratic_coordinate_graph_ring_X,map_mul,map_add,map_mul] at h
    exact h
  refine ⟨hEtβ,hβr,hReg,ht0,hResidue,b,?_,hLabel,hAxes,?_⟩
  · intro a
    change (b0 (e a)).hom = (bF a).hom
    rw [hb0 a]
  · intro a i
    rw [map_add,map_mul,hResidue,ht0,zero_mul,add_zero]

end
end BiranII.OriginalQuadraticCommonGraphRingRoster
