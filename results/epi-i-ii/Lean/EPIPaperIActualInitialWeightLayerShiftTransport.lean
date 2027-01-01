import EPIPaperIActualInitialWeightIdealRemainderShiftGlobal

/-! Dependent substitution along the weighted layer isomorphism. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}}

/-- Typed form of the actual native remainder-shift representative
statement. The native source and target are literal cokernels of the
specified ideal-sheaf inclusions; the ring element is the same global t. -/
def NativeWeightLayerShiftReadback (A A' B B' : X.IdealSheafData)
    (hA : A' ≤ A) (hB : B' ≤ B) (t : Γ(X,⊤)) (r : ℕ) : Prop :=
  ∃ e : cokernel (A'.sheafHomOfLE hA) ≅ cokernel (B'.sheafHomOfLE hB),
    ∀ (V : X.Opens) (a : Γ(A.sheaf,V)) (b : Γ(B.sheaf,V)),
      (B.sheafι.app V b : Γ(X,V)) =
        HMul.hMul (α := Γ(X,V)) (β := Γ(X,V)) (γ := Γ(X,V))
          ((X.presheaf.map V.leTop.op t)^r) (A.sheafι.app V a) →
      e.hom.app V ((cokernel.π (A'.sheafHomOfLE hA)).app V a) =
        (cokernel.π (B'.sheafHomOfLE hB)).app V b

/-- Substitute the two actual source ideal equalities into the entire
native shift statement. This transports both the cokernel and its
numerator representative together, without constructing dependent
eqToHom morphisms or re-elaborating their composition. -/
theorem nativeWeightLayerShiftReadback_congr_source
    (A A' K K' B B' : X.IdealSheafData)
    (hA : A' ≤ A) (hK : K' ≤ K) (hB : B' ≤ B)
    (t : Γ(X,⊤)) (r : ℕ) (ha : A = K) (ha' : A' = K') :
    NativeWeightLayerShiftReadback A A' B B' hA hB t r →
      NativeWeightLayerShiftReadback K K' B B' hK hB t r := by
  cases ha
  cases ha'
  exact id

end
end EPIPaperI.ActualInitialWeightIdeals
