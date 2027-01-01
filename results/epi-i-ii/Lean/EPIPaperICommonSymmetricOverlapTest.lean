import EPIPaperICommonSymmetricIntegral

/-! Compare two regular sections in the function field without choosing a uniformizer or coordinates for the generic stalk. -/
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

def Agree (s : Γ(T,U)) (t : Γ(T,O)) : Prop :=
  ∃ (A : X.Opens) (_ : Nonempty A) (f : A ⟶ U) (g : A ⟶ O),
    T.presheaf.map f.op s = T.presheaf.map g.op t

variable {s : Γ(T,U)} {t : Γ(T,O)} {r : Γ(T,Z)}

theorem Agree.symm (p : Agree s t) : Agree t s := by
  obtain ⟨A,x,f,g,k⟩ := p
  exact ⟨A,x,g,f,k.symm⟩

theorem Agree.trans [IsIntegral X] (p : Agree s t) (q : Agree t r) : Agree s r := by
  obtain ⟨A,x,f,g,k⟩ := p
  obtain ⟨B,y,a,b,l⟩ := q
  let i : A ⊓ B ⟶ A := homOfLE inf_le_left
  let j : A ⊓ B ⟶ B := homOfLE inf_le_right
  refine ⟨A ⊓ B,meet x y,i ≫ f,j ≫ b,?_⟩
  rw [← nested T s f i,k,nested T t g i (j ≫ a),← nested T t a j,l,nested T r b j (j ≫ b)]

theorem Agree.overlap [IsIntegral X] (p : Agree s t) (h : Detects T)
    (i : Z ⟶ U) (j : Z ⟶ O) :
    T.presheaf.map i.op s = T.presheaf.map j.op t := by
  obtain ⟨A,x,f,g,k⟩ := p
  apply TopCat.Presheaf.IsSheaf.section_ext T.isSheaf
  intro y hy
  refine ⟨Z,le_rfl,hy,?_⟩
  apply congrArg (T.presheaf.map (homOfLE (show Z ≤ Z from le_rfl)).op)
  let a : A ⊓ Z ⟶ A := homOfLE inf_le_left
  let b : A ⊓ Z ⟶ Z := homOfLE inf_le_right
  refine h b (meet x (show Nonempty Z from ⟨⟨y,hy⟩⟩)) ?_
  rw [nested T s i b (a ≫ f),nested T t j b (a ≫ g),
    ← nested T s f a,← nested T t g a,k]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
