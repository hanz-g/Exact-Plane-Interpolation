import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-! Native degreewise monomial bases on an actual affine graded
symmetric algebra. The prescribed degree-one basis is retained, and
the higher basis is the literal product of its native sections, so it
can be consumed by the actual pulled-Rees multiplication map. -/
namespace EPI.NativeGradedSymmetricAffineBasis
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry DirectSum
set_option autoImplicit false
noncomputable section
universe u v
variable {X : Scheme.{u}}

private def degreeSectionsIso (F : QuasicoherentSheaf X) (U : X.Opens)
    (hU : IsAffineOpen U) (n : ℕ) :
    ((Scheme.Modules.sectionsFunctor U).obj F.obj).symmetricPower n ≅
      (Scheme.Modules.sectionsFunctor U).obj (((gradedSymmetricAlgebra X).obj F).obj.X n) :=
  Scheme.Modules.symmetricPowerSectionsIso (F.obj : X.Modules) hU n ≪≫
    (Scheme.Modules.sectionsFunctor U).mapIso
      (eqToIso (gradedSymmetricAlgebra_obj_obj_X F n).symm)

/-- A basis of the actual degree-one native component on an affine
induces the exact native product basis in every degree. -/
theorem actual_native_graded_symmetric_affine_basis_products {ι : Type v}
    (F : QuasicoherentSheaf X) (U : X.Opens) (hU : IsAffineOpen U)
    (b : Module.Basis ι Γ(X,U) Γ(((gradedSymmetricAlgebra X).obj F).obj.X 1,U))
    (m : ℕ) :
    ∃ B : Module.Basis (Sym ι m) Γ(X,U) Γ(((gradedSymmetricAlgebra X).obj F).obj.X m,U),
      ∀ s : Sym ι m,
        B s = (((s : Multiset ι).map fun i ↦
          DirectSum.of (fun n ↦ Γ(((gradedSymmetricAlgebra X).obj F).obj.X n,U)) 1
            (b i)).prod) m := by
  let R := Γ(X,U)
  let M : ModuleCat R := (Scheme.Modules.sectionsFunctor U).obj (F.obj : X.Modules)
  let eD (n : ℕ) : M.symmetricPower n ≃ₗ[R]
      Γ(((gradedSymmetricAlgebra X).obj F).obj.X n,U) :=
    (degreeSectionsIso F U hU n).toLinearEquiv
  let H := TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv R M
  let b0 := b.map ((eD 1).symm.trans H)
  let bm := (b0.symmetricAlgebraHomogeneous m).map (eD m)
  let E := gradedSymmetricAlgebraSectionsEquiv F hU
  have hb0 (i : ι) : b0 i = H ((eD 1).symm (b i)) :=
    Module.Basis.map_apply b ((eD 1).symm.trans H) i
  have hOne (i : ι) : eD 1 (H.symm (b0 i)) = b i :=
    (congrArg (fun z : M => eD 1 (H.symm z)) (hb0 i)).trans
      ((congrArg (eD 1) (H.symm_apply_apply ((eD 1).symm (b i)))).trans
        ((eD 1).apply_symm_apply (b i)))
  have hι (i : ι) : ((H.symm (b0 i)).val : SymmetricAlgebra R M) =
      SymmetricAlgebra.ι R M (b0 i) :=
    TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleOneEquiv_symm_apply R M (b0 i)
  have hgen (i : ι) : E (SymmetricAlgebra.ι R M (b0 i)) =
      DirectSum.of (fun n ↦ Γ(((gradedSymmetricAlgebra X).obj F).obj.X n,U)) 1 (b i) := by
    have h : E (H.symm (b0 i)).val =
        DirectSum.of (fun n ↦ Γ(((gradedSymmetricAlgebra X).obj F).obj.X n,U)) 1
          (eD 1 (H.symm (b0 i))) :=
      gradedSymmetricAlgebraSectionsEquiv_homogeneous F hU 1 (H.symm (b0 i))
    rw [hι i,hOne i] at h
    exact h
  refine ⟨bm,?_⟩
  intro s
  let q := b0.symmetricAlgebraHomogeneous m s
  have hq : (q : SymmetricAlgebra R M) =
      ((s : Multiset ι).map fun i ↦ SymmetricAlgebra.ι R M (b0 i)).prod :=
    Module.Basis.coe_symmetricAlgebraHomogeneous_apply b0 m s
  have hprod : E q.val = ((s : Multiset ι).map fun i ↦
      DirectSum.of (fun n ↦ Γ(((gradedSymmetricAlgebra X).obj F).obj.X n,U)) 1 (b i)).prod := by
    rw [hq,map_multiset_prod,Multiset.map_map]
    simp only [Function.comp_def,hgen]
  have hdeg : E q.val =
      DirectSum.of (fun n ↦ Γ(((gradedSymmetricAlgebra X).obj F).obj.X n,U)) m (eD m q) :=
    gradedSymmetricAlgebraSectionsEquiv_homogeneous F hU m q
  have h := congrArg
    (fun z : ⨁ n, Γ(((gradedSymmetricAlgebra X).obj F).obj.X n,U) ↦ z m)
    (hdeg.symm.trans hprod)
  have hsame :
      (DirectSum.of (fun n : ℕ => (Γ(((gradedSymmetricAlgebra X).obj F).obj.X n,U) : Type u)) m (eD m q)) m =
        eD m q :=
    DirectSum.of_eq_same (β := fun n : ℕ => (Γ(((gradedSymmetricAlgebra X).obj F).obj.X n,U) : Type u)) m (eD m q)
  have hB : bm s = eD m q :=
    Module.Basis.map_apply (b0.symmetricAlgebraHomogeneous m) (eD m) s
  exact hB.trans (hsame.symm.trans h)

end
end EPI.NativeGradedSymmetricAffineBasis
