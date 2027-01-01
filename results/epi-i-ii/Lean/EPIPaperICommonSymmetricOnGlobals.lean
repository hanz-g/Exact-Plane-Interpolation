import EPIPaperICommonSymmetricLocality

/-! Paper I, profiles (3.2): impose the order conditions on the coefficients of an actual twisted global section. Each affine test uses its own pair of bases. -/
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

variable {j : D ⟶ V} {q : V ⟶ W}
variable {b : Pair V U} {b' : Pair V O}

variable [V.IsQuasicoherent]

def coords (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame T U)
    (s : Γ(symPow V m ⊗ T,⊤)) : Fin (m+1) → Γ(X,U) :=
  (localForm h b l m).symm ((symPow V m ⊗ T).presheaf.map U.leTop.op s)

def Allowed (j : D ⟶ V) (q : V ⟶ W) (I : X.IdealSheafData) (u : ℕ → ℕ)
    (s : Γ(symPow V m ⊗ T,⊤)) : Prop :=
  ∀ (U : X.Opens) (h : IsAffineOpen U) (e : LineFrame D U) (b : Pair V U),
    Adapted j q e b → ∀ l : LineFrame T U, coords h b l s ∈ flag (I.ideal ⟨U,h⟩) u m

theorem restrict_test (f : O ⟶ U) (h : IsAffineOpen U) (k : IsAffineOpen O)
    {e : LineFrame D U} {e' : LineFrame D O}
    (t : Adapted j q e b) (t' : Adapted j q e' b')
    (l : LineFrame T U) (l' : LineFrame T O) (I : X.IdealSheafData) {u : ℕ → ℕ}
    (d : Monotone u) (s : Γ(symPow V m ⊗ T,⊤)) :
    coords k b' l' s ∈ flag (I.ideal ⟨O,k⟩) u m ↔
      baseMap f ∘ coords h b l s ∈ flag (I.ideal ⟨O,k⟩) u m := by
  have a := overlap_flag f h k t t' l l' (I.ideal ⟨O,k⟩) d
    ((symPow V m ⊗ T).presheaf.map U.leTop.op s)
  have g : U.leTop.op ≫ f.op = O.leTop.op := Subsingleton.elim _ _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,g] at a
  exact a

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
