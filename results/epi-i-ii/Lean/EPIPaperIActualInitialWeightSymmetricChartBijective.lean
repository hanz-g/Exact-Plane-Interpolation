import EPIPaperIActualInitialWeightSymmetricDegreeOneChartBasis
import EPINativeGradedSymmetricAffineBasisProducts

/-! The literal canonical symmetric-to-pulled-Rees map is bijective
over each actual regular weight chart. Both module bases use the same
selected two normal coordinate functions and the same native word. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits Opposite MvPolynomial RingTheory.Sequence
open TauCeti.AlgebraicGeometry
open EPIPaperI.ActualInitialWeightRees EPI.NativeGradedSymmetricAffineBasis
open scoped AlgebraicGeometry DirectSum
set_option autoImplicit false
noncomputable section
universe u
variable {X G : Scheme.{u}}

/-- On the actual closed curve affine chart, the native canonical map
sends the original monomial basis to the original basis of j^*K^m.
It is bijective as a map on actual native sections. -/
theorem actual_native_weighted_sym_pow_map_bijective_chart
    (j : G ⟶ X) [IsClosedImmersion j] (K : X.IdealSheafData) (U : X.affineOpens)
    (x t : Γ(X,U.val)) (ν m : ℕ) (hν : 0 < ν)
    (hreg : IsWeaklyRegular Γ(X,U.val) [x,t])
    (hK : K.ideal U = Ideal.span ({x,t^ν} : Set Γ(X,U.val)))
    (hJ : j.ker.ideal U = Ideal.span ({x,t} : Set Γ(X,U.val))) :
    Function.Bijective ((actual_native_pulled_rees_sym_pow_map j K m).app (j ⁻¹ᵁ U.val)) := by
  let V := j ⁻¹ᵁ U.val
  let S := Γ(G,V)
  let M : G.Modules := nativePulledReesSymPower j K m
  let N : G.Modules := (Scheme.Modules.pullback j).obj (K^m).sheaf
  let φ : M ⟶ N := actual_native_pulled_rees_sym_pow_map j K m
  let L : Γ(M,V) →ₗ[S] Γ(N,V) := ModuleCat.Hom.hom (R := S) (φ.val.app (op V))
  let s := nativeWeightedChartReesGenerator K U x t ν hK
  have hV : IsAffineOpen V := U.property.preimage j
  obtain ⟨b1,hb1⟩ := actual_native_weighted_symmetric_degree_one_chart_basis
    j K U x t ν hν hreg hK hJ
  obtain ⟨bg,hbg⟩ := actual_native_graded_symmetric_affine_basis_products
    (pulledReesGenerators j K) V hV b1 m
  let E := nativePulledReesSymDegreeIso j K m
  let e := ((Scheme.Modules.sectionsFunctor V).mapIso E).toLinearEquiv
  let bs := bg.map e
  obtain ⟨bt,hbt⟩ := actual_native_weighted_pulled_power_monomial_basis
    j K U x t ν m hν hreg hK hJ
  have hBasis (z : Sym (Fin 2) m) : L (bs z) = bt z := by
    have hex : ∃ f : Fin m → Fin 2, Sym.ofVector (List.Vector.ofFn f) = z := by
      let v : List.Vector (Fin 2) m :=
        ⟨(z : Multiset (Fin 2)).toList, (Multiset.length_toList _).trans (Sym.card_coe (s := z))⟩
      refine ⟨v.get,?_⟩
      rw [List.Vector.ofFn_get]
      exact Sym.coe_injective (Multiset.coe_toList (z : Multiset (Fin 2)))
    obtain ⟨f,rfl⟩ := hex
    have hg : bg (Sym.ofVector (List.Vector.ofFn f)) =
        nativePulledReesSymWord j K U.val V le_rfl m (fun i => s (f i)) m := by
      have hcoe : (Sym.ofVector (List.Vector.ofFn f) : Multiset (Fin 2)) =
          (List.ofFn f : Multiset (Fin 2)) :=
        congrArg (fun l : List (Fin 2) => (l : Multiset (Fin 2))) (List.Vector.toList_ofFn f)
      let A : ℕ → Type u := fun n => Γ((pulledReesSym j K).obj.X n,V)
      let g (i : Fin 2) : A 1 := b1 i
      have hp : bg (Sym.ofVector (List.Vector.ofFn f)) =
          (((List.ofFn f : Multiset (Fin 2)).map fun i => DirectSum.of A 1 (g i)).prod) m :=
        (hbg (Sym.ofVector (List.Vector.ofFn f))).trans
          (congrArg (fun z : Multiset (Fin 2) =>
            ((z.map fun i => DirectSum.of A 1 (g i)).prod) m) hcoe)
      have hlist :
          (((List.ofFn f : Multiset (Fin 2)).map fun i => DirectSum.of A 1 (g i)).prod) m =
            (∏ i, DirectSum.of A 1 (g (f i))) m := by
        simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,Function.comp_def,List.prod_ofFn]
      have hw : (∏ i, DirectSum.of A 1 (g (f i))) =
          nativePulledReesSymWord j K U.val V le_rfl m (fun i => s (f i)) := by
        unfold nativePulledReesSymWord
        exact Finset.prod_congr rfl fun i _ =>
          congrArg (DirectSum.of A 1) (hb1 (f i))
      exact hp.trans (hlist.trans (congrArg (fun z : ⨁ n, A n => z m) hw))
    have hS : bs (Sym.ofVector (List.Vector.ofFn f)) =
        e (nativePulledReesSymWord j K U.val V le_rfl m (fun i => s (f i)) m) :=
      (Module.Basis.map_apply bg e (Sym.ofVector (List.Vector.ofFn f))).trans (congrArg e hg)
    have h := actual_native_pulled_rees_sym_pow_word j K U.val V le_rfl m m (fun i => s (f i))
    have hReal : L (e (nativePulledReesSymWord j K U.val V le_rfl m (fun i => s (f i)) m)) =
        j.pullbackSectionsLE (K^m).sheaf U.val V le_rfl
          (nativeWeightedReesNumerator K U.val m (fun i => s (f i))) := h
    exact (congrArg L hS).trans (hReal.trans
      ((Scheme.Hom.pullbackSectionsLE_self j (K^m).sheaf U.val
        (nativeWeightedReesNumerator K U.val m (fun i => s (f i)))).trans (hbt f).symm))
  let d := bs.repr.trans bt.repr.symm
  have hD (z : Sym (Fin 2) m) : d (bs z) = bt z :=
    (congrArg bt.repr.symm (bs.repr_self z)).trans (bt.repr_symm_single_one z)
  have hL : L = d.toLinearMap :=
    bs.ext (fun z => (hBasis z).trans (hD z).symm)
  exact Eq.mp (congrArg (fun f : Γ(M,V) →ₗ[S] Γ(N,V) => Function.Bijective f) hL.symm)
    d.bijective

end
end EPIPaperI.ActualInitialWeightIdeals
