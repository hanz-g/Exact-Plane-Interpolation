import EPIPaperIActualInitialWeightIdealMultiplication

/-! The actual cokernel map and its values on every open, without choosing local representatives of an inverse. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits RingTheory.Sequence
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X : Scheme.{u}} {ι : Type v} {A B A' B' : X.IdealSheafData}

variable (hA : A' ≤ A) (hB : B' ≤ B) (t : Γ(X,⊤)) (r : ℕ)


def Reads (ψ : modLayer hA ⟶ modLayer hB) : Prop :=
  ∀ (V : X.Opens) (a : Γ(A.sheaf,V)) (b : Γ(B.sheaf,V)),
    underlying B V b = scalarAt t r V * underlying A V a →
      ψ.app V ((readLayer hA).app V a) = (readLayer hB).app V b

theorem layer_map
    (U : ι → X.affineOpens) (h : ⨆ i, (U i).val = ⊤)
    (m : ∀ i, ∀ y ∈ A.ideal (U i), scalarAt t r (U i).val * y ∈ B.ideal (U i))
    (m' : ∀ i, ∀ y ∈ A'.ideal (U i), scalarAt t r (U i).val * y ∈ B'.ideal (U i)) :
    ∃ ψ : modLayer hA ⟶ modLayer hB, Reads hA hB t r ψ := by
  obtain ⟨φ,p⟩ := on_ideals t r U h m
  obtain ⟨φ',p'⟩ := on_ideals t r U h m'
  have sq : A'.sheafHomOfLE hA ≫ φ = φ' ≫ B'.sheafHomOfLE hB := by
    apply (cancel_mono B.sheafι).mp
    erw [Category.assoc,p,Category.assoc,B'.sheafHomOfLE_sheafι,p']
    unfold act
    erw [← Category.assoc,A'.sheafHomOfLE_sheafι]
  have z : A'.sheafHomOfLE hA ≫ φ ≫ cokernel.π (B'.sheafHomOfLE hB) = 0 := by
    rw [← Category.assoc,sq,Category.assoc,cokernel.condition,comp_zero]
  refine ⟨cokernel.desc _ _ z,fun V a b k => ?_⟩
  have v : φ.app V a = b :=
    B.sheafι_app_injective V ((congrArg (fun l => (l : A.sheaf ⟶ _).app V a) p).trans
      ((act_read (A:=A) t r V a).trans k.symm))
  exact (congrArg (fun l => (l : A.sheaf ⟶ modLayer hB).app V a)
    (cokernel.π_desc _ _ z)).trans (congrArg ((readLayer hB).app V) v)

end
end EPIPaperI.ActualInitialWeightIdeals
