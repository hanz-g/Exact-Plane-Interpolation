import BiranIIOriginalAffinePointedCoordinateGraphRingRoster

/-! Reindex the actual finite common pointed étale graph (Fin n) to the
original finite label roster. The coefficient maps are not re-chosen:
on every label e a they are exactly the original Spec.preimage maps
of the same affine common graph chart. -/
namespace BiranII.OriginalFiniteCommonGraphRingRoster
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.PointedEtaleGraphRoster BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalAffinePointedCoordinateGraphRingRoster
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {k : Type u} [Field k] {ι : Type v} [Fintype ι]
variable (A : ι → Type u) [∀ a, CommRing (A a)] [∀ a, Algebra k (A a)]
variable (coord : ∀ a, MvPolynomial (Fin 2) k →ₐ[k] A a)
variable (rho : ∀ a, A a →ₐ[k] k) (dir : ι → Fin 2 → k)
variable (hzero : ∀ a j, rho a (coord a (MvPolynomial.X j)) = 0)
variable [hEta : ∀ a, Etale (Spec.map (CommRingCat.ofHom (coord a).toRingHom))]

theorem actual_original_finite_common_graph_ring_roster :
    let n := Fintype.card ι
    let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
    let o := parameterZero (k := k)
    let F (a : Fin n) : PointedEtaleOver o :=
      let _ : Etale (Spec.map (CommRingCat.ofHom (coord (e a)).toRingHom)) := hEta (e a)
      pointedOriginalCoordinateGraph (coord (e a)) (rho (e a)) (dir (e a)) (hzero (e a))
    let C := commonPointedEtale o n F
    ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ C.cover.obj)
      (z : Spec (CommRingCat.of k) ⟶ Spec R),
      IsOpenImmersion j ∧ z ≫ j = C.cover.point ∧
      let β : CommRingCat.of (Polynomial k) ⟶ R := Spec.preimage (j ≫ C.cover.base)
      let r : R ⟶ CommRingCat.of k := Spec.preimage z
      let bF (a : Fin n) : CommRingCat.of (A (e a)) ⟶ R :=
        Spec.preimage ((j ≫ C.projection a) ≫
          pullback.fst (Spec.map (CommRingCat.ofHom (coord (e a)).toRingHom)) (coordinateGraph (dir (e a))))
      Etale (Spec.map β) ∧
      β ≫ r = CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)) ∧
      ∃ b : ∀ a : ι, CommRingCat.of (A a) ⟶ R,
        (∀ a : Fin n, b (e a) = bF a) ∧
        (∀ a : ι, CommRingCat.ofHom (coord a).toRingHom ≫ b a =
          CommRingCat.ofHom (coordinateGraphRing (dir a)) ≫ β) ∧
        ∀ a : ι, b a ≫ r = CommRingCat.ofHom (rho a).toRingHom := by
  intro n e o F C
  let _ : ∀ a : Fin n, Etale (Spec.map (CommRingCat.ofHom (coord (e a)).toRingHom)) :=
    fun a => hEta (e a)
  obtain ⟨R,j,z,hj,hz,hEt,hr,hBC,hBL⟩ :=
    actual_pointed_coordinate_common_affine_ring_roster n (fun a => A (e a))
      (fun a => coord (e a)) (fun a => rho (e a)) (fun a => dir (e a))
      (fun a => hzero (e a))
  refine ⟨R,j,z,hj,hz,?_⟩
  intro β r bF
  let b := Equiv.piCongrLeft (fun a : ι => CommRingCat.of (A a) ⟶ R) e bF
  have hb (a : Fin n) : b (e a) = bF a := by
    change (Equiv.piCongrLeft (fun i : ι => CommRingCat.of (A i) ⟶ R) e) bF (e a) = bF a
    exact Equiv.piCongrLeft_apply_apply (fun i : ι => CommRingCat.of (A i) ⟶ R) e bF a
  refine ⟨hEt,hr,b,hb,?_,?_⟩
  · intro a
    obtain ⟨j,rfl⟩ := e.surjective a
    rw [hb j]
    exact hBC j
  · intro a
    obtain ⟨j,rfl⟩ := e.surjective a
    rw [hb j]
    exact hBL j

end
end BiranII.OriginalFiniteCommonGraphRingRoster
