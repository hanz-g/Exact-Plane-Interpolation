import EPIPaperIActualInitialWeightAffinePolynomialEquiv
import EPIPaperIActualInitialWeightPulledReesSymmetric

/-! The affine degree-m polynomial chart is attached to the same
specified closed immersion and the actual pulled Rees numerator. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits Opposite MvPolynomial RingTheory.Sequence
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.ActualInitialWeightRees EPI.NativeIdealProductLayerPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X G : Scheme.{u}}

/-- The actual quotient polynomial chart in Veronese degree m is the
sections of the pushforward of j^*(K^m). The original numerator is
read back by the actual adjunction unit, not a newly chosen module. -/
theorem actual_native_weighted_pulled_power_polynomial_equiv
    (j : G ⟶ X) [IsClosedImmersion j] (K : X.IdealSheafData) (U : X.affineOpens)
    (x t : Γ(X,U.val)) (ν m : ℕ) (hν : 0 < ν)
    (hreg : IsWeaklyRegular Γ(X,U.val) [x,t])
    (hK : K.ideal U = Ideal.span ({x,t^ν} : Set Γ(X,U.val)))
    (hJ : j.ker.ideal U = Ideal.span ({x,t} : Set Γ(X,U.val))) :
    ∃ e : ((homogeneousSubmodule (Fin 2)
        (Γ(X,U.val) ⧸ Ideal.span ({x,t} : Set Γ(X,U.val))) m).restrictScalars Γ(X,U.val))
      ≃ₗ[Γ(X,U.val)]
      Γ((Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj (K^m).sheaf),U.val),
      ∀ (F : homogeneousSubmodule (Fin 2) Γ(X,U.val) m)
        (a : Γ((K^m).sheaf,U.val)),
        (K^m).sheafι.app U.val a = F.val.eval (initialWeightPair x t ν) →
        e (initialWeightPolynomialReduction (Ideal.span ({x,t} : Set Γ(X,U.val))) m F) =
          j.pullbackSections (K^m).sheaf U.val a := by
  let h := nativeIdealProductLE j K m
  have hA : (K^m).ideal U = initialWeightIdeal x t ν (ν*m+0) := by
    change (K.ideal U)^m = initialWeightIdeal x t ν (ν*m+0)
    rw [hK]
    simpa only [Nat.add_zero] using (initialWeightIdeal_block_power_eq x t ν m).symm
  have hB : (j.ker*K^m).ideal U = initialWeightIdeal x t ν (ν*m+0+1) := by
    change j.ker.ideal U * (K.ideal U)^m = initialWeightIdeal x t ν (ν*m+0+1)
    rw [hJ,hK]
    simpa only [Nat.add_zero] using (initialWeightIdeal_block_next_eq x t ν m hν).symm
  obtain ⟨e,he⟩ := actual_native_weighted_affine_polynomial_equiv
    (K^m) (j.ker*K^m) h U x t ν m 0 hν hreg hA hB
  let E := actual_native_ideal_product_layer_pullback_iso j (K^m) h
  let eE := ((Scheme.Modules.sectionsFunctor U.val).mapIso E).toLinearEquiv
  refine ⟨e ≪≫ₗ eE,?_⟩
  intro F a ha
  have ha' : (K^m).sheafι.app U.val a = t^0*F.val.eval (initialWeightPair x t ν) := by
    simpa only [pow_zero,one_mul] using ha
  change eE (e (initialWeightPolynomialReduction
    (Ideal.span ({x,t} : Set Γ(X,U.val))) m F)) = j.pullbackSections (K^m).sheaf U.val a
  rw [he F a ha']
  change E.hom.app U.val ((cokernel.π ((j.ker*K^m).sheafHomOfLE h)).app U.val a) =
    j.pullbackSections (K^m).sheaf U.val a
  have hp := actual_native_ideal_product_layer_pullback_iso_π j (K^m) h
  exact congrArg (fun f : (K^m).sheaf ⟶
      (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj (K^m).sheaf) =>
        f.app U.val a) hp

end
end EPIPaperI.ActualInitialWeightIdeals
