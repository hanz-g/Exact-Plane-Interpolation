import EPIPaperICommonSymmetricDetection

/-! Dense detection on arbitrary opens follows from detection on nested adapted affines. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {Z : X.Opens}

theorem detects_basis [IsIntegral X] {ι : Type v} (A : ι → X.Opens)
    (h : Opens.IsBasis (Set.range A))
    (r : ∀ i k (f : A k ⟶ A i), Nonempty ↥(A k) →
      Function.Injective (T.presheaf.map f.op)) : Detects T := by
  intro U O e m s t b
  apply TopCat.Presheaf.IsSheaf.section_ext T.isSheaf
  intro x hx
  obtain ⟨_,⟨i,rfl⟩,p,y⟩ := Opens.isBasis_iff_nbhd.mp h hx
  refine ⟨A i,y,p,?_⟩
  have z : genericPoint X ∈ A i ⊓ O := ⟨contains _ ⟨⟨x,p⟩⟩,contains _ m⟩
  obtain ⟨_,⟨k,rfl⟩,u,d⟩ := Opens.isBasis_iff_nbhd.mp h z
  let g := homOfLE (d.trans inf_le_left)
  let l := homOfLE (d.trans inf_le_right)
  refine r i k g ⟨⟨_,u⟩⟩ ?_
  exact (nested T s (homOfLE y) g (l ≫ e)).trans
    ((nested T s e l (l ≫ e)).symm.trans
      ((congrArg (T.presheaf.map l.op) b).trans
        ((nested T t e l (l ≫ e)).trans (nested T t (homOfLE y) g (l ≫ e)).symm)))

theorem detects [IsIntegral X] [V.IsQuasicoherent]
    {M : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}
    (a : (ShortComplex.mk j q z).ShortExact) (L : InvertibleSheaf X) (m : ℕ) :
    Detects (symPow V m ⊗ L.obj) := by
  apply detects_basis _ (cover a L)
  intro i k f n
  have : Nonempty k.domain := n
  exact detects_chart f i.affine k.affine i.good k.good i.twist k.twist m

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
