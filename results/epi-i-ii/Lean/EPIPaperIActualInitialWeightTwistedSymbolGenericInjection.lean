import EPIPaperIActualInitialWeightTwistedRefinedChartBasis
import EPIPaperIActualInitialWeightGenericSymbolInjection
import EPIActualNativeFrameTransport
import BiranIINativeSubopenFrameIso
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-! Original Lemma 3.1 lower symbols, now with the actual ambient
line pulled to the same integral curve. The local monomial basis
survives exact affine refinements and the native line frame.
Hence no nonzero twisted symbol can disappear at the generic point. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits Opposite RingTheory.Sequence
open MonoidalCategory TopologicalSpace
open EPIPaperI.ActualInitialWeightRees BiranII.NativeGenericPointModule
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open BiranII.NativeSubopenFrameIso
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X G : Scheme.{u}}

theorem actual_native_weighted_twisted_symmetric_symbol_generic_injective {ι : Type v}
    (j : G ⟶ X) [IsClosedImmersion j] [IsIntegral G]
    (K : X.IdealSheafData) (t : Γ(X,⊤)) (ν m : ℕ) (hν : 0 < ν)
    (U : ι → X.affineOpens) (hcover : ⨆ i, (U i).val = ⊤)
    (x : ∀ i, Γ(X,(U i).val))
    (hK : ∀ i, K.ideal (U i) =
      Ideal.span ({x i,(X.presheaf.map (U i).val.leTop.op t)^ν} : Set Γ(X,(U i).val)))
    (hJ : ∀ i, j.ker.ideal (U i) =
      Ideal.span ({x i,X.presheaf.map (U i).val.leTop.op t} : Set Γ(X,(U i).val)))
    (hreg : ∀ i, IsWeaklyRegular Γ(X,(U i).val)
      [x i,X.presheaf.map (U i).val.leTop.op t])
    (T : X.Modules) [T.IsQuasicoherent] (hT : HasNativeCofinalFrames T) :
    let g := nativeGenericPointArrow G
    Function.Injective (g.pullbackSectionsLE
      (siteTensor ((Scheme.Modules.pullback j).obj T) (nativePulledReesSymPower j K m))
      ⊤ ⊤ g.preimage_top.ge) := by
  let S : G.Modules := nativePulledReesSymPower j K m
  let M : G.Modules := (Scheme.Modules.pullback j).obj (K^m).sheaf
  let L : G.Modules := (Scheme.Modules.pullback j).obj T
  let N : G.Modules := siteTensor L S
  let C : G.Modules := siteTensor L M
  let F : S ⟶ M := actual_native_pulled_rees_sym_pow_map j K m
  let hF : IsIso F := actual_native_weighted_sym_pow_map_isIso j K t ν m hν U hcover x hK hJ hreg
  let eF : S ≅ M := @asIso G.Modules _ S M F hF
  let E : N ≅ C := TauCeti.SheafOfModules.tensorProductCongrRight G.sheaf (M := L) eF
  let : S.IsQuasicoherent := Scheme.Modules.isQuasicoherent_symmetricPower m
    ((Scheme.Modules.pullback j).obj K.sheaf)
  let : L.IsQuasicoherent := by
    change ((Scheme.Modules.pullback j).obj T).IsQuasicoherent
    infer_instance
  let eN : L ⊗ S ≅ N :=
    (SheafOfModules.tensorUnderlyingIso (R := G.sheaf) L S) ≪≫
      (TauCeti.SheafOfModules.tensorProductIso G.sheaf L S).symm
  let : N.IsQuasicoherent := (SheafOfModules.isQuasicoherent G.ringCatSheaf).prop_of_iso eN
    (Scheme.Modules.isQuasicoherent_tensorObj G L S)
  let g := nativeGenericPointArrow G
  let : IsDominant g := by
    change IsDominant (G.fromSpecStalk (genericPoint G))
    infer_instance
  have hL : HasNativeCofinalFrames L := pullback_hasNativeCofinalFrames j T hT
  let V : ι → G.Opens := fun i => j ⁻¹ᵁ (U i).val
  have hVcover : ⨆ i, V i = ⊤ := by
    change (⨆ i, j ⁻¹ᵁ (U i).val) = ⊤
    rw [← Scheme.Hom.preimage_iSup,hcover,Scheme.Hom.preimage_top]
  let B := {w : ι × G.affineOpens // w.2.val ≤ V w.1 ∧
    Nonempty (SheafOfModules.unit w.2.val.toScheme.ringCatSheaf ≅ L.restrict w.2.val.ι)}
  let W : B → G.Opens := fun z => z.val.2.val
  have hWcover : ⨆ z, W z = ⊤ := by
    apply top_unique
    intro p _
    obtain ⟨i,hpi⟩ := Opens.mem_iSup.mp (hVcover.ge (Opens.mem_top p))
    obtain ⟨P,hPV,hpP,⟨eP⟩⟩ := hL (V i) p hpi
    obtain ⟨Q,hQa,hpQ,hQP⟩ := exists_isAffineOpen_mem_and_subset hpP
    let eQ := native_restricted_frame_iso L P eP Q hQP
    let b : B := ⟨(i,⟨Q,hQa⟩),hQP.trans hPV,⟨eQ⟩⟩
    exact Opens.mem_iSup.mpr ⟨b,hpQ⟩
  change Function.Injective (g.pullbackSectionsLE N ⊤ ⊤ g.preimage_top.ge)
  intro a b hab
  refine TopCat.Sheaf.eq_of_locally_eq'
    (⟨N.presheaf,N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat G)
    W ⊤ (fun z => (W z).leTop) hWcover.ge a b ?_
  intro z
  by_cases hz : Nonempty (W z)
  · let : Nonempty (W z) := hz
    let i := z.val.1
    let A := z.val.2
    obtain ⟨eA⟩ := z.property.2
    obtain ⟨bC,_⟩ := actual_native_weighted_twisted_refined_chart_basis
      j K (U i) (x i) (X.presheaf.map (U i).val.leTop.op t) ν m hν
      (hreg i) (hK i) (hJ i) L A z.property.1 eA
    let e : Γ(N,W z) ≃ₗ[Γ(G,W z)] Γ(C,W z) :=
      ((Scheme.Modules.sectionsFunctor (W z)).mapIso E).toLinearEquiv
    let : Module.Free Γ(G,W z) Γ(N,W z) := Module.Free.of_basis (bC.map e.symm)
    let : Module.Flat Γ(G,W z) Γ(N,W z) := inferInstance
    have hp : g ⁻¹ᵁ W z = ⊤ := actual_native_generic_preimage_top G (W z)
    have hWa : IsAffineOpen (W z) := A.property
    have hinj := g.pullbackSectionsLE_injective_of_flat N hWa (isAffineOpen_top _) hp.ge
      (g.appLE_injective_of_isDominant (W z) ⊤ hp.ge)
    change N.presheaf.map (W z).leTop.op a = N.presheaf.map (W z).leTop.op b
    apply hinj
    exact (g.pullbackSectionsLE_map N ⊤ ⊤ g.preimage_top.ge
      (W z).leTop hp.ge a).trans (hab.trans
      (g.pullbackSectionsLE_map N ⊤ ⊤ g.preimage_top.ge
        (W z).leTop hp.ge b).symm)
  · let : IsEmpty (W z) := not_nonempty_iff.mp hz
    change N.presheaf.map (W z).leTop.op a = N.presheaf.map (W z).leTop.op b
    exact Scheme.Modules.section_ext_of_isEmpty _ _

end
end EPIPaperI.ActualInitialWeightIdeals
