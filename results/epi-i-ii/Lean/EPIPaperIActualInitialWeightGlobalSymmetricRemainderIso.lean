import EPIPaperIActualInitialWeightProductRemainderIso
import EPIPaperIActualInitialWeightNativeWordSections
import EPIPaperIActualInitialWeightSymmetricMapIso

/-! Exact original weighted layer readback. The native canonical
symmetric word map is composed with the verified original product to
remainder quotient isomorphism. Rigid typed word operands are explicitly
expanded by the independent literal audit. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits RingTheory.Sequence
open EPIPaperI.ActualInitialWeightRees
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X G : Scheme.{u}}

private theorem nativeAppComp {Y : Scheme.{u}} {M N P : Y.Modules}
    (f : M ⟶ N) (g : N ⟶ P) (V : Y.Opens) (a : Γ(M,V)) :
    (f ≫ g).app V a = g.app V (f.app V a) := rfl

theorem actual_native_initial_weight_sym_remainder_iso {ι : Type v}
    (j : G ⟶ X) [IsClosedImmersion j] (I : ℕ → X.IdealSheafData) (t : Γ(X,⊤))
    (ν m r : ℕ) (hr : r < ν) (U : ι → X.affineOpens)
    (hcover : ⨆ i, (U i).val = ⊤) (x : ∀ i, Γ(X,(U i).val))
    (hI : ∀ i w, (I w).ideal (U i) =
      initialWeightIdeal (x i) (X.presheaf.map (U i).val.leTop.op t) ν w)
    (hJ : ∀ i, j.ker.ideal (U i) =
      Ideal.span ({x i,X.presheaf.map (U i).val.leTop.op t} : Set Γ(X,(U i).val)))
    (hreg : ∀ i, IsWeaklyRegular Γ(X,(U i).val)
      [x i,X.presheaf.map (U i).val.leTop.op t]) :
    let hB := actual_native_initial_weight_successor I t ν (ν*m+r) U hcover x hI
    ∃ φ : (Scheme.Modules.pushforward j).obj (nativePulledReesSymPower j (I ν) m) ≅
        cokernel ((I (ν*m+r+1)).sheafHomOfLE hB),
      ∀ (V : X.Opens) (s : Fin m → Γ((I ν).reesAlgebra.obj.X 1,V))
        (b : Γ((I (ν*m+r)).sheaf,V)),
        ((I (ν*m+r)).sheafι.app V b : Γ(X,V)) =
          HMul.hMul (α := Γ(X,V)) (β := Γ(X,V)) (γ := Γ(X,V))
            ((X.presheaf.map V.leTop.op t)^r)
            (((I ν)^m).sheafι.app V (nativeWeightedReesNumerator (I ν) V m s)) →
        Scheme.Modules.Hom.app φ.hom V (nativeWeightedSymWord j (I ν) V m s) =
            (cokernel.π ((I (ν*m+r+1)).sheafHomOfLE hB)).app V b := by
  let K := I ν
  let hB := actual_native_initial_weight_successor I t ν (ν*m+r) U hcover x hI
  have hLayer := actual_native_initial_weight_product_remainder_iso
    j I t ν m r hr U hcover x hI hJ hreg hB
  unfold NativeWeightLayerShiftReadback at hLayer
  obtain ⟨E,hE⟩ := hLayer
  have hK (i : ι) : K.ideal (U i) =
      Ideal.span ({x i,(X.presheaf.map (U i).val.leTop.op t)^ν} : Set Γ(X,(U i).val)) := by
    change (I ν).ideal (U i) = _
    rw [hI i ν]
    simpa only [Nat.mul_one,pow_one] using
      initialWeightIdeal_block_power_eq (x i) (X.presheaf.map (U i).val.leTop.op t) ν 1
  let : IsIso (actual_native_pulled_rees_sym_pow_map j K m) :=
    actual_native_weighted_sym_pow_map_isIso j K t ν m ((Nat.zero_le r).trans_lt hr)
      U hcover x hK hJ hreg
  let F := actual_native_pulled_rees_sym_layer_map j K m
  let : IsIso F := by
    change IsIso ((Scheme.Modules.pushforward j).map (actual_native_pulled_rees_sym_pow_map j K m) ≫
      (EPI.NativeIdealProductLayerPullback.actual_native_ideal_product_layer_pullback_iso
        j (K^m) (nativeIdealProductLE j K m)).inv)
    infer_instance
  refine ⟨asIso F ≪≫ E,?_⟩
  intro V s b hab
  let a : Γ((K^m).sheaf,V) := nativeWeightedReesNumerator K V m s
  let z : Γ((Scheme.Modules.pushforward j).obj (nativePulledReesSymPower j K m),V) :=
    nativeWeightedSymWord j K V m s
  let πK := cokernel.π ((j.ker*K^m).sheafHomOfLE (nativeIdealProductLE j K m))
  let πB := cokernel.π ((I (ν*m+r+1)).sheafHomOfLE hB)
  have hf : Scheme.Modules.Hom.app F V z = πK.app V a :=
    actual_native_weighted_sym_word_on_product_layer j K V m s
  have he : E.hom.app V (πK.app V a) = πB.app V b := hE V a b hab
  change Scheme.Modules.Hom.app (F ≫ E.hom) V z = πB.app V b
  exact (nativeAppComp F E.hom V z).trans ((congrArg (E.hom.app V) hf).trans he)

end
end EPIPaperI.ActualInitialWeightIdeals
