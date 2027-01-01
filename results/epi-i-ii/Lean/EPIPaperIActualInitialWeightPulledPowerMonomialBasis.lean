import EPIPaperIActualInitialWeightPulledPowerIntrinsicPolynomialEquiv
import EPIPaperIActualInitialWeightReesWordFunctions
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import Mathlib.Data.Sym.Basic

/-! On the actual affine closed curve chart, the pulled Rees components
have the precise monomial basis given by the two actual chosen
functions in the normal direction. Each basis element is the pullback
of the actual native Rees word numerator. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits Opposite DirectSum MvPolynomial RingTheory.Sequence
open EPIPaperI.ActualInitialWeightRees
open scoped AlgebraicGeometry DirectSum
set_option autoImplicit false
noncomputable section
universe u
variable {X G : Scheme.{u}}

private theorem weight_pair_mem_native_ideal_power_one
    (K : X.IdealSheafData) (U : X.affineOpens) (x t : Γ(X,U.val)) (ν : ℕ)
    (hK : K.ideal U = Ideal.span ({x,t^ν} : Set Γ(X,U.val))) (i : Fin 2) :
    initialWeightPair x t ν i ∈ (K^1).sections U.val := by
  rw [(K^1).sections_eq_ideal U]
  change initialWeightPair x t ν i ∈ (K.ideal U)^1
  rw [pow_one,hK]
  fin_cases i
  · change x ∈ Ideal.span ({x,t^ν} : Set Γ(X,U.val))
    exact Ideal.subset_span (by simp)
  · change t^ν ∈ Ideal.span ({x,t^ν} : Set Γ(X,U.val))
    exact Ideal.subset_span (by simp)

/-- The two original actual degree-one ideal sections. -/
def nativeWeightedChartIdealSection
    (K : X.IdealSheafData) (U : X.affineOpens) (x t : Γ(X,U.val)) (ν : ℕ)
    (hK : K.ideal U = Ideal.span ({x,t^ν} : Set Γ(X,U.val))) (i : Fin 2) :
    Γ((K^1).sheaf,U.val) :=
  (K^1).sectionMk (initialWeightPair x t ν i)
    (weight_pair_mem_native_ideal_power_one K U x t ν hK i)

/-- Transport just these actual degree-one sections to the native
Rees degree-one component. -/
def nativeWeightedChartReesGenerator
    (K : X.IdealSheafData) (U : X.affineOpens) (x t : Γ(X,U.val)) (ν : ℕ)
    (hK : K.ideal U = Ideal.span ({x,t^ν} : Set Γ(X,U.val))) (i : Fin 2) :
    Γ(K.reesAlgebra.obj.X 1,U.val) :=
  (eqToIso (congrFun K.reesAlgebra_obj_X 1)).inv.app U.val
    (nativeWeightedChartIdealSection K U x t ν hK i)

theorem actual_native_weighted_chart_rees_generator_readback
    (K : X.IdealSheafData) (U : X.affineOpens) (x t : Γ(X,U.val)) (ν : ℕ)
    (hK : K.ideal U = Ideal.span ({x,t^ν} : Set Γ(X,U.val))) (i : Fin 2) :
    (eqToIso (congrFun K.reesAlgebra_obj_X 1)).hom.app U.val
      (nativeWeightedChartReesGenerator K U x t ν hK i) =
      nativeWeightedChartIdealSection K U x t ν hK i := by
  let E := eqToIso (congrFun K.reesAlgebra_obj_X 1)
  let a := nativeWeightedChartIdealSection K U x t ν hK i
  change E.hom.app U.val (E.inv.app U.val a) = a
  exact congrArg (fun f : (K^1).sheaf ⟶ (K^1).sheaf => f.app U.val a) E.inv_hom_id

theorem actual_native_weighted_chart_rees_generator_function
    (K : X.IdealSheafData) (U : X.affineOpens) (x t : Γ(X,U.val)) (ν : ℕ)
    (hK : K.ideal U = Ideal.span ({x,t^ν} : Set Γ(X,U.val))) (i : Fin 2) :
    (K^1).sheafι.app U.val ((eqToHom (congrFun K.reesAlgebra_obj_X 1)).app U.val
      (nativeWeightedChartReesGenerator K U x t ν hK i)) = initialWeightPair x t ν i := by
  have h := actual_native_weighted_chart_rees_generator_readback K U x t ν hK i
  exact (congrArg (fun z : Γ((K^1).sheaf,U.val) => (K^1).sheafι.app U.val z) h).trans
    ((K^1).sheafι_app_sectionMk _ _)

/-- The literal pulled Rees power has a basis of the actual native
products of the two original coordinate functions, on the actual
closed-curve affine chart. Every word gives its monomial basis vector. -/
theorem actual_native_weighted_pulled_power_monomial_basis
    (j : G ⟶ X) [IsClosedImmersion j] (K : X.IdealSheafData) (U : X.affineOpens)
    (x t : Γ(X,U.val)) (ν m : ℕ) (hν : 0 < ν)
    (hreg : IsWeaklyRegular Γ(X,U.val) [x,t])
    (hK : K.ideal U = Ideal.span ({x,t^ν} : Set Γ(X,U.val)))
    (hJ : j.ker.ideal U = Ideal.span ({x,t} : Set Γ(X,U.val))) :
    ∃ b : Module.Basis (Sym (Fin 2) m) Γ(G,j ⁻¹ᵁ U.val)
      Γ((Scheme.Modules.pullback j).obj (K^m).sheaf,j ⁻¹ᵁ U.val),
      ∀ f : Fin m → Fin 2, b (Sym.ofVector (List.Vector.ofFn f)) =
        j.pullbackSections (K^m).sheaf U.val
          (nativeWeightedReesNumerator K U.val m (fun i => nativeWeightedChartReesGenerator K U x t ν hK (f i))) := by
  let R := Γ(X,U.val)
  let S := Γ(G,j ⁻¹ᵁ U.val)
  obtain ⟨e,he⟩ := actual_native_weighted_pulled_power_intrinsic_polynomial_equiv
    j K U x t ν m hν hreg hK hJ
  let b0 := (TauCeti.homogeneousMonomialBasis (σ := Fin 2) (R := S) m).reindex
    (Sym.equivFinsuppDegree (Fin 2) m).symm
  let b := b0.map e
  refine ⟨b,?_⟩
  intro f
  let d := Sym.equivFinsuppDegree (Fin 2) m (Sym.ofVector (List.Vector.ofFn f))
  let F : homogeneousSubmodule (Fin 2) R m := TauCeti.homogeneousMonomialBasis m d
  let P : homogeneousSubmodule (Fin 2) S m := TauCeti.homogeneousMonomialBasis m d
  let s := fun i => nativeWeightedChartReesGenerator K U x t ν hK (f i)
  have hP : (P : MvPolynomial (Fin 2) S) = F.val.map (j.app U.val).hom := by
    have h := TauCeti.mapHomogeneousSubmodule_homogeneousMonomialBasis (j.app U.val).hom m d
    exact (congrArg (fun z : homogeneousSubmodule (Fin 2) S m => z.val) h).symm
  have hF : F.val = ∏ i, MvPolynomial.X (f i) := by
    change ((TauCeti.homogeneousMonomialBasis (σ := Fin 2) (R := R) m d : homogeneousSubmodule (Fin 2) R m) :
      MvPolynomial (Fin 2) R) = _
    rw [TauCeti.coe_homogeneousMonomialBasis]
    have hd : d.val = (List.ofFn f : Multiset (Fin 2)).toFinsupp := by
      change (Sym.equivFinsuppDegree (Fin 2) m (Sym.ofVector (List.Vector.ofFn f))).val = _
      rw [Sym.coe_equivFinsuppDegree_apply]
      exact congrArg (fun l : List (Fin 2) => (l : Multiset (Fin 2)).toFinsupp)
        (List.Vector.toList_ofFn f)
    rw [hd,← List.prod_ofFn]
    symm
    simpa only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,Function.comp_def] using
      TauCeti.prod_map_X_eq_monomial (R := R) (List.ofFn f : Multiset (Fin 2))
  have hEval : F.val.eval (initialWeightPair x t ν) = ∏ i, initialWeightPair x t ν (f i) := by
    rw [hF,map_prod]
    simp only [MvPolynomial.eval_X]
  have ha : (K^m).sheafι.app U.val (nativeWeightedReesNumerator K U.val m s) =
      F.val.eval (initialWeightPair x t ν) := by
    refine (actual_native_weighted_rees_word_underlying_product K U m s).trans ?_
    have hprod : (∏ i : Fin m, (show R from (K^1).sheafι.app U.val
        ((eqToHom (congrFun K.reesAlgebra_obj_X 1)).app U.val (s i)))) =
        ∏ i : Fin m, initialWeightPair x t ν (f i) :=
      Finset.prod_congr rfl (fun i _ => actual_native_weighted_chart_rees_generator_function K U x t ν hK (f i))
    exact hprod.trans hEval.symm
  have h0 : b0 (Sym.ofVector (List.Vector.ofFn f)) = P :=
    Module.Basis.reindex_apply (TauCeti.homogeneousMonomialBasis (σ := Fin 2) (R := S) m)
      (Sym.equivFinsuppDegree (Fin 2) m).symm (Sym.ofVector (List.Vector.ofFn f))
  have hb : b (Sym.ofVector (List.Vector.ofFn f)) = e P :=
    (Module.Basis.map_apply b0 e (Sym.ofVector (List.Vector.ofFn f))).trans (congrArg e h0)
  exact hb.trans (he F P _ hP ha)

end
end EPIPaperI.ActualInitialWeightIdeals
