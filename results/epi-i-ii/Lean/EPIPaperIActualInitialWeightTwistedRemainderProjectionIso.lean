import EPIPaperIActualInitialWeightGlobalSymmetricRemainderIso
import BiranIINativeProjectionFormulaFramed
import EPIActualSiteTensorPureFrameTransport

/-! The original weighted remainder symbol with the actual ambient
line. Compose the genuine original weighted remainder isomorphism
with the canonical projection formula for the same immersion.
For every open the symbol of the original numerator reads back as the
pure pulled line section and the same original symmetric word. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits RingTheory.Sequence
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.ActualInitialWeightRees EPI.ActualOpenDualFrame
open EPI.ActualSiteTensorSection EPI.ActualNativePullbackSections
open BiranII.NativeProjectionFormulaArrow BiranII.NativeProjectionFormulaFramed
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X G : Scheme.{u}}

theorem actual_native_weighted_twisted_sym_remainder_iso {ι : Type v}
    (j : G ⟶ X) [IsClosedImmersion j] (I : ℕ → X.IdealSheafData) (t : Γ(X,⊤))
    (ν m r : ℕ) (hr : r < ν) (U : ι → X.affineOpens)
    (hcover : ⨆ i, (U i).val = ⊤) (x : ∀ i, Γ(X,(U i).val))
    (hI : ∀ i w, (I w).ideal (U i) =
      initialWeightIdeal (x i) (X.presheaf.map (U i).val.leTop.op t) ν w)
    (hJ : ∀ i, j.ker.ideal (U i) =
      Ideal.span ({x i,X.presheaf.map (U i).val.leTop.op t} : Set Γ(X,(U i).val)))
    (hreg : ∀ i, IsWeaklyRegular Γ(X,(U i).val)
      [x i,X.presheaf.map (U i).val.leTop.op t])
    (T : X.Modules) (hT : HasNativeCofinalFrames T) :
    let hB := actual_native_initial_weight_successor I t ν (ν*m+r) U hcover x hI
    let C : X.Modules := cokernel ((I (ν*m+r+1)).sheafHomOfLE hB)
    let S : G.Modules := nativePulledReesSymPower j (I ν) m
    let L : G.Modules := (Scheme.Modules.pullback j).obj T
    ∃ E : siteTensor T C ≅ (Scheme.Modules.pushforward j).obj (siteTensor L S),
      ∀ (V : X.Opens) (a : Γ(T,V))
        (s : Fin m → Γ((I ν).reesAlgebra.obj.X 1,V))
        (b : Γ((I (ν*m+r)).sheaf,V)),
        ((I (ν*m+r)).sheafι.app V b : Γ(X,V)) =
          HMul.hMul (α := Γ(X,V)) (β := Γ(X,V)) (γ := Γ(X,V))
            ((X.presheaf.map V.leTop.op t)^r)
            (((I ν)^m).sheafι.app V (nativeWeightedReesNumerator (I ν) V m s)) →
        Scheme.Modules.Hom.app E.hom V
          (pureSection T C V a ((cokernel.π ((I (ν*m+r+1)).sheafHomOfLE hB)).app V b)) =
        pureSection L S (j ⁻¹ᵁ V) (actualNativePullSection j T V a)
          (nativeWeightedSymWord j (I ν) V m s) := by
  let hB := actual_native_initial_weight_successor I t ν (ν*m+r) U hcover x hI
  let C : X.Modules := cokernel ((I (ν*m+r+1)).sheafHomOfLE hB)
  let S : G.Modules := nativePulledReesSymPower j (I ν) m
  let P : X.Modules := (Scheme.Modules.pushforward j).obj S
  let L : G.Modules := (Scheme.Modules.pullback j).obj T
  let Q : X.Modules := (Scheme.Modules.pushforward j).obj (siteTensor L S)
  obtain ⟨E,hE⟩ := actual_native_initial_weight_sym_remainder_iso j I t ν m r hr U hcover x hI hJ hreg
  let E₁ : siteTensor T C ≅ siteTensor T P :=
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := T) E.symm
  let f : siteTensor T P ⟶ Q := nativeProjectionFormulaArrow j T S
  let hf : IsIso f := actual_native_projection_formula_isIso j T S hT
  let E₂ : siteTensor T P ≅ Q := @asIso X.Modules _ _ _ f hf
  refine ⟨E₁ ≪≫ E₂,?_⟩
  intro V a s b hb
  let π := cokernel.π ((I (ν*m+r+1)).sheafHomOfLE hB)
  let z : Γ(P,V) := nativeWeightedSymWord j (I ν) V m s
  have h₁ : Scheme.Modules.Hom.app E.hom V z = π.app V b := hE V s b hb
  have h₂ : Scheme.Modules.Hom.app E.inv V (π.app V b) = z :=
    (congrArg (Scheme.Modules.Hom.app E.inv V) h₁.symm).trans
      (congrArg (fun q : P ⟶ P => Scheme.Modules.Hom.app q V z) E.hom_inv_id)
  have h₃ : Scheme.Modules.Hom.app E₁.hom V
      (pureSection T C V a (π.app V b)) = pureSection T P V a (Scheme.Modules.Hom.app E.inv V (π.app V b)) :=
    pureSection_tensorCongrRight (M := T) (N := C) (N' := P) E.symm V a (π.app V b)
  have h₄ : Scheme.Modules.Hom.app E₁.hom V
      (pureSection T C V a (π.app V b)) = pureSection T P V a z :=
    h₃.trans (congrArg (pureSection T P V a) h₂)
  change Scheme.Modules.Hom.app f V
    (Scheme.Modules.Hom.app E₁.hom V (pureSection T C V a (π.app V b))) = _
  exact (congrArg (Scheme.Modules.Hom.app f V) h₄).trans
    (actual_native_projection_formula_on_pure j T S V a z)

end
end EPIPaperI.ActualInitialWeightIdeals
