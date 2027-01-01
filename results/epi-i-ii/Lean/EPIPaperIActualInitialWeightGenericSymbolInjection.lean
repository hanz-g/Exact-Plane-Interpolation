import EPIPaperIActualInitialWeightSymmetricMapIso
import EPIPaperIActualInitialWeightPulledPowerMonomialBasis
import BiranIINativeGenericPointModule
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-! The actual lower symbol on the specified integral curve has no
nonzero global section vanishing at the generic fiber. Every affine
chart basis is supplied by the proven original weighted ideal
monomial readback, not an assumed free bundle. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits Opposite RingTheory.Sequence
open EPIPaperI.ActualInitialWeightRees BiranII.NativeGenericPointModule
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X G : Scheme.{u}}

theorem actual_native_weighted_pulled_power_generic_injective {ι : Type v}
    (j : G ⟶ X) [IsClosedImmersion j] [IsIntegral G]
    (K : X.IdealSheafData) (t : Γ(X,⊤)) (ν m : ℕ) (hν : 0 < ν)
    (U : ι → X.affineOpens) (hcover : ⨆ i, (U i).val = ⊤)
    (x : ∀ i, Γ(X,(U i).val))
    (hK : ∀ i, K.ideal (U i) =
      Ideal.span ({x i,(X.presheaf.map (U i).val.leTop.op t)^ν} : Set Γ(X,(U i).val)))
    (hJ : ∀ i, j.ker.ideal (U i) =
      Ideal.span ({x i,X.presheaf.map (U i).val.leTop.op t} : Set Γ(X,(U i).val)))
    (hreg : ∀ i, IsWeaklyRegular Γ(X,(U i).val)
      [x i,X.presheaf.map (U i).val.leTop.op t]) :
    let g := nativeGenericPointArrow G
    Function.Injective (g.pullbackSectionsLE
      ((Scheme.Modules.pullback j).obj (K^m).sheaf) ⊤ ⊤ g.preimage_top.ge) := by
  let M : G.Modules := (Scheme.Modules.pullback j).obj (K^m).sheaf
  let g := nativeGenericPointArrow G
  let : M.IsQuasicoherent := by
    change ((Scheme.Modules.pullback j).obj (K^m).sheaf).IsQuasicoherent
    infer_instance
  let : IsDominant g := by
    change IsDominant (G.fromSpecStalk (genericPoint G))
    infer_instance
  let V : ι → G.Opens := fun i => j ⁻¹ᵁ (U i).val
  have hVcover : ⨆ i, V i = ⊤ := by
    change (⨆ i, j ⁻¹ᵁ (U i).val) = ⊤
    rw [← Scheme.Hom.preimage_iSup,hcover,Scheme.Hom.preimage_top]
  change Function.Injective (g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge)
  intro a b hab
  refine TopCat.Sheaf.eq_of_locally_eq'
    (⟨M.presheaf,M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat G)
    V ⊤ (fun i => (V i).leTop) hVcover.ge a b ?_
  intro i
  by_cases hi : Nonempty (V i)
  · let : Nonempty (V i) := hi
    have hV : IsAffineOpen (V i) := (U i).property.preimage j
    have hp : g ⁻¹ᵁ V i = ⊤ := actual_native_generic_preimage_top G (V i)
    obtain ⟨basis,_⟩ := actual_native_weighted_pulled_power_monomial_basis
      j K (U i) (x i) (X.presheaf.map (U i).val.leTop.op t) ν m hν (hreg i) (hK i) (hJ i)
    let : Module.Free Γ(G,V i) Γ(M,V i) := by
      change Module.Free Γ(G,j ⁻¹ᵁ (U i).val)
        Γ((Scheme.Modules.pullback j).obj (K^m).sheaf,j ⁻¹ᵁ (U i).val)
      exact Module.Free.of_basis basis
    let : Module.Flat Γ(G,V i) Γ(M,V i) := inferInstance
    have hinj := g.pullbackSectionsLE_injective_of_flat M hV (isAffineOpen_top _) hp.ge
      (g.appLE_injective_of_isDominant (V i) ⊤ hp.ge)
    change M.presheaf.map (V i).leTop.op a = M.presheaf.map (V i).leTop.op b
    apply hinj
    exact (g.pullbackSectionsLE_map M ⊤ ⊤ g.preimage_top.ge
      (V i).leTop hp.ge a).trans (hab.trans
      (g.pullbackSectionsLE_map M ⊤ ⊤ g.preimage_top.ge
        (V i).leTop hp.ge b).symm)
  · let : IsEmpty (V i) := not_nonempty_iff.mp hi
    change M.presheaf.map (V i).leTop.op a = M.presheaf.map (V i).leTop.op b
    exact Scheme.Modules.section_ext_of_isEmpty _ _

/-- The same canonical native symmetric symbol is detected by its
actual generic fiber. No generic finite-dimensional substitute is used. -/
theorem actual_native_weighted_symmetric_symbol_generic_injective {ι : Type v}
    (j : G ⟶ X) [IsClosedImmersion j] [IsIntegral G]
    (K : X.IdealSheafData) (t : Γ(X,⊤)) (ν m : ℕ) (hν : 0 < ν)
    (U : ι → X.affineOpens) (hcover : ⨆ i, (U i).val = ⊤)
    (x : ∀ i, Γ(X,(U i).val))
    (hK : ∀ i, K.ideal (U i) =
      Ideal.span ({x i,(X.presheaf.map (U i).val.leTop.op t)^ν} : Set Γ(X,(U i).val)))
    (hJ : ∀ i, j.ker.ideal (U i) =
      Ideal.span ({x i,X.presheaf.map (U i).val.leTop.op t} : Set Γ(X,(U i).val)))
    (hreg : ∀ i, IsWeaklyRegular Γ(X,(U i).val)
      [x i,X.presheaf.map (U i).val.leTop.op t]) :
    let g := nativeGenericPointArrow G
    Function.Injective (g.pullbackSectionsLE
      (nativePulledReesSymPower j K m) ⊤ ⊤ g.preimage_top.ge) := by
  let N : G.Modules := nativePulledReesSymPower j K m
  let M : G.Modules := (Scheme.Modules.pullback j).obj (K^m).sheaf
  let g := nativeGenericPointArrow G
  let F : N ⟶ M := actual_native_pulled_rees_sym_pow_map j K m
  let : IsIso F := actual_native_weighted_sym_pow_map_isIso j K t ν m hν U hcover x hK hJ hreg
  let e := asIso F
  change Function.Injective (g.pullbackSectionsLE N ⊤ ⊤ g.preimage_top.ge)
  intro s t' h
  apply (ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app e.hom ⊤)).injective
  have hinj := actual_native_weighted_pulled_power_generic_injective j K t ν m hν U hcover x hK hJ hreg
  apply hinj
  change g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge (Scheme.Modules.Hom.app F ⊤ s) =
    g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge (Scheme.Modules.Hom.app F ⊤ t')
  exact (g.pullbackSectionsLE_naturality N ⊤ ⊤ g.preimage_top.ge F s).symm.trans
    ((congrArg (Scheme.Modules.Hom.app ((Scheme.Modules.pullback g).map F) ⊤) h).trans
      (g.pullbackSectionsLE_naturality N ⊤ ⊤ g.preimage_top.ge F t'))

end
end EPIPaperI.ActualInitialWeightIdeals
