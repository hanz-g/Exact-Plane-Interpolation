import EPIPaperIActualNativeFormalMarkResidueKernel
import EPIPaperICommonSymmetricReadTop

/-! All binary Taylor coefficients vanishing in degree zero at the actual
formal marking means that the original global symmetric section vanishes
upon the native closed-scheme pullback at that marking. The same frame
and same actual structure ring map are used. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.TwoWeights.Branch
open Lift (atOpen cut_after)
open scoped AlgebraicGeometry BigOperators
open TopologicalSpace
universe u
variable {K S : Type u} [Field K] [Field S] [Algebra K S]
variable {X : Scheme.{u}} [X.Over (Spec (.of K))]
variable {V L : X.Modules} [V.IsQuasicoherent]
variable {I : X.IdealSheafData} {U : X.Opens} {m : ℕ}

theorem actual_native_formal_binary_zero_mark
    (T : Branch.AtTrace (K:=K) I S) (hQ : T.g (IsLocalRing.closedPoint (PowerSeries S)) ∈ U)
    (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame L U)
    (hU : (((centre S ≫ T.g).ker).support : Set X) ⊆ U)
    (s : Γ(symPow V m ⊗ L,⊤))
    (hv : ∀ i : Fin (m+1), PowerSeries.constantCoeff (T.read hQ (coords h b l s i)) = 0) :
    (let J := (centre S ≫ T.g).ker
     J.subschemeι.pullbackSectionsLE (symPow V m ⊗ L) ⊤ ⊤ J.subschemeι.preimage_top.ge s = 0) := by
  let F := symPow V m ⊗ L
  let J := (centre S ≫ T.g).ker
  let g := J.subschemeι
  have r : ⊤ ≤ g ⁻¹ᵁ U := by
    intro x _
    exact hU (J.range_subschemeι.subset ⟨x,rfl⟩)
  let c := coords h b l s
  let e := localForm h b l m
  let B := Pi.basisFun Γ(X,U) (Fin (m+1))
  have hc (i : Fin (m+1)) : c i ∈ J.ideal ⟨U,h⟩ :=
    (T.actual_mark_residue_kernel hQ h _).mp (hv i)
  have hz (i : Fin (m+1)) : atOpen g r (c i) = 0 := by
    have hz₀ : g.app U (c i) = 0 := by
      have k := hc i
      rwa [← J.ker_subschemeι_app,RingHom.mem_ker] at k
    have hf : atOpen g (le_refl (g ⁻¹ᵁ U)) (c i) = 0 :=
      (ConcreteCategory.congr_hom g.appLE_eq_app _).trans hz₀
    have hd := cut_after g (le_refl (g ⁻¹ᵁ U)) (homOfLE r) (c i)
    exact hd.symm.trans (by rw [hf,map_zero])
  have hSum : (∑ i, c i • B i) = c := by
    simpa only [B,Pi.basisFun_repr] using B.sum_repr c
  have hLoc : F.presheaf.map U.leTop.op s = ∑ i, c i • e (B i) := by
    calc
      F.presheaf.map U.leTop.op s = e c := (e.apply_symm_apply _).symm
      _ = e (∑ i, c i • B i) := congrArg e hSum.symm
      _ = ∑ i, c i • e (B i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact e.toLinearMap.map_smul (c i) (B i)
  let P := g.pullbackSectionsLE F U ⊤ r
  have hZero : P (F.presheaf.map U.leTop.op s) = 0 := by
    rw [hLoc,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [LinearMap.map_smulₛₗ,hz i,zero_smul]
  change g.pullbackSectionsLE F ⊤ ⊤ g.preimage_top.ge s = 0
  exact (g.pullbackSectionsLE_map F ⊤ ⊤ g.preimage_top.ge U.leTop r s).symm.trans hZero

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
