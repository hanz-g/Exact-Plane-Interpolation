import EPIPaperIActualInitialWeightPulledPowerMonomialBasis

/-! The actual two normal-coordinate sections induce the degree-one
basis on the literal native graded symmetric algebra. No new local
basis is chosen or assumed. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits Opposite DirectSum MvPolynomial RingTheory.Sequence
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
open EPIPaperI.ActualInitialWeightRees
open scoped AlgebraicGeometry DirectSum
set_option autoImplicit false
noncomputable section
universe u
variable {X G : Scheme.{u}}

/-- On the full inverse image of the actual affine chart, the pulled
Rees degree-one component identifies the same pullback of a native
degree-one section with the original K^1 numerator. -/
theorem actual_native_weighted_pulled_rees_generator_degree_one
    (j : G ⟶ X) (K : X.IdealSheafData) (U : X.Opens)
    (s : Γ(K.reesAlgebra.obj.X 1,U)) :
    (nativePulledReesDegreeIso j K 1).hom.app (j ⁻¹ᵁ U)
      (nativePulledReesDegreeOneSection j K U (j ⁻¹ᵁ U) le_rfl s) =
      j.pullbackSections (K^1).sheaf U
        ((eqToHom (congrFun K.reesAlgebra_obj_X 1)).app U s) := by
  let V := j ⁻¹ᵁ U
  let Q : G.Modules := (Scheme.Modules.pullback j).obj (K.reesAlgebra.obj.X 1)
  let p := pullback_obj_obj_X j K.reesAlgebra 1
  let a := j.pullbackSectionsLE (K.reesAlgebra.obj.X 1) U V le_rfl s
  let g : K.reesAlgebra.obj.X 1 ⟶ (K^1).sheaf :=
    eqToHom (congrFun K.reesAlgebra_obj_X 1)
  have ha : (eqToIso p).hom.app V ((eqToIso p).inv.app V a) = a :=
    congrArg (fun f : Q ⟶ Q => f.app V a) (eqToIso p).inv_hom_id
  change ((Scheme.Modules.pullback j).map g).app V
      ((eqToIso p).hom.app V ((eqToIso p).inv.app V a)) =
      j.pullbackSections (K^1).sheaf U (g.app U s)
  have h := j.pullbackSectionsLE_naturality (K.reesAlgebra.obj.X 1) U V le_rfl g s
  exact (congrArg (((Scheme.Modules.pullback j).map g).app V) ha).trans
    (h.trans (Scheme.Hom.pullbackSectionsLE_self j (K^1).sheaf U (g.app U s)))

/-- The actual native source degree-one basis on the closed-curve
affine open consists of the two specified pulled original functions. -/
theorem actual_native_weighted_symmetric_degree_one_chart_basis
    (j : G ⟶ X) [IsClosedImmersion j] (K : X.IdealSheafData) (U : X.affineOpens)
    (x t : Γ(X,U.val)) (ν : ℕ) (hν : 0 < ν)
    (hreg : IsWeaklyRegular Γ(X,U.val) [x,t])
    (hK : K.ideal U = Ideal.span ({x,t^ν} : Set Γ(X,U.val)))
    (hJ : j.ker.ideal U = Ideal.span ({x,t} : Set Γ(X,U.val))) :
    ∃ b : Module.Basis (Fin 2) Γ(G,j ⁻¹ᵁ U.val)
      Γ((pulledReesSym j K).obj.X 1,j ⁻¹ᵁ U.val),
      ∀ i : Fin 2, b i = (nativePulledReesSymGenerator j K).app (j ⁻¹ᵁ U.val)
        (nativePulledReesDegreeOneSection j K U.val (j ⁻¹ᵁ U.val) le_rfl
          (nativeWeightedChartReesGenerator K U x t ν hK i)) := by
  let V := j ⁻¹ᵁ U.val
  let s := nativeWeightedChartReesGenerator K U x t ν hK
  let d := nativePulledReesDegreeIso j K 1
  let c := gradedSymmetricAlgebraXOneIso (pulledReesGenerators j K)
  let E := c ≪≫ d
  let e := ((Scheme.Modules.sectionsFunctor V).mapIso E).toLinearEquiv
  obtain ⟨b0,hb0⟩ := actual_native_weighted_pulled_power_monomial_basis
    j K U x t ν 1 hν hreg hK hJ
  let b1 := b0.reindex (Sym.oneEquiv : Fin 2 ≃ Sym (Fin 2) 1).symm
  let b := b1.map e.symm
  refine ⟨b,?_⟩
  intro i
  have htarget : b1 i =
      j.pullbackSections (K^1).sheaf U.val
        ((eqToHom (congrFun K.reesAlgebra_obj_X 1)).app U.val (s i)) := by
    have h := hb0 (fun _ : Fin 1 => i)
    have hidx : Sym.ofVector (List.Vector.ofFn (fun _ : Fin 1 => i)) = Sym.oneEquiv i := by
      apply Sym.coe_injective
      change ((List.Vector.ofFn (fun _ : Fin 1 => i)).toList : Multiset (Fin 2)) = {i}
      exact (congrArg (fun l : List (Fin 2) => (l : Multiset (Fin 2)))
        (List.Vector.toList_ofFn (fun _ : Fin 1 => i))).trans (by rfl)
    let A : ℕ → Type u := fun n => Γ(K.reesAlgebra.obj.X n,U.val)
    have hw : nativeReesWord K U.val 1 (fun _ : Fin 1 => s i) =
        DirectSum.of A 1 (s i) :=
      Fin.prod_univ_one (fun _ : Fin 1 => DirectSum.of A 1 (s i))
    have h1 : (nativeReesWord K U.val 1 (fun _ : Fin 1 => s i)) 1 = s i :=
      (congrArg (fun z : ⨁ n, A n => z 1) hw).trans
        (DirectSum.of_eq_same (β := A) 1 (s i))
    have hn : nativeWeightedReesNumerator K U.val 1 (fun _ : Fin 1 => s i) =
        (eqToHom (congrFun K.reesAlgebra_obj_X 1)).app U.val (s i) :=
      congrArg ((eqToHom (congrFun K.reesAlgebra_obj_X 1)).app U.val) h1
    have hb1 : b1 i = b0 (Sym.oneEquiv i) :=
      Module.Basis.reindex_apply b0 (Sym.oneEquiv : Fin 2 ≃ Sym (Fin 2) 1).symm i
    exact hb1.trans ((congrArg b0 hidx.symm).trans
      (h.trans (congrArg (j.pullbackSections (K^1).sheaf U.val) hn)))
  let z := nativePulledReesDegreeOneSection j K U.val V le_rfl (s i)
  have hcz : c.hom.app V (c.inv.app V z) = z :=
    congrArg (fun f : (pulledRees j K).obj.X 1 ⟶ (pulledRees j K).obj.X 1 => f.app V z) c.inv_hom_id
  have hE : e (c.inv.app V z) =
      j.pullbackSections (K^1).sheaf U.val
        ((eqToHom (congrFun K.reesAlgebra_obj_X 1)).app U.val (s i)) := by
    change d.hom.app V (c.hom.app V (c.inv.app V z)) = _
    exact (congrArg (d.hom.app V) hcz).trans
      (actual_native_weighted_pulled_rees_generator_degree_one j K U.val (s i))
  have hb : b i = e.symm (b1 i) := Module.Basis.map_apply b1 e.symm i
  exact hb.trans ((congrArg e.symm htarget).trans
    ((congrArg e.symm hE.symm).trans (e.symm_apply_apply (c.inv.app V z))))

end
end EPIPaperI.ActualInitialWeightIdeals
