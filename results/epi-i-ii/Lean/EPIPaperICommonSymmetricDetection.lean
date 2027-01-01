import EPIPaperICommonSymmetricActualProfile

/-! A section of a framed symmetric power on an integral curve is detected on any smaller adapted nonempty open. -/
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

def Detects (T : X.Modules) : Prop :=
  ∀ {U O : X.Opens} (i : O ⟶ U), Nonempty O → Function.Injective (T.presheaf.map i.op)

theorem contains [IsIntegral X] (U : X.Opens) (a : Nonempty U) :
    genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using a)

theorem meet [IsIntegral X] (a : Nonempty U) (b : Nonempty O) : Nonempty ↥(U ⊓ O) :=
  ⟨⟨_,contains U a,contains O b⟩⟩

theorem nested (T : X.Modules) (s : Γ(T,U)) (i : O ⟶ U) (k : Z ⟶ O) (g : Z ⟶ U) :
    T.presheaf.map k.op (T.presheaf.map i.op s) = T.presheaf.map g.op s := by
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,Subsingleton.elim (i.op ≫ k.op) g.op]

theorem detects_chart [IsIntegral X] [V.IsQuasicoherent] {j : D ⟶ V} {q : V ⟶ W}
    {b : Pair V U} {b' : Pair V O} {e : LineFrame D U} {e' : LineFrame D O}
    (f : O ⟶ U) (h : IsAffineOpen U) (k : IsAffineOpen O)
    (t : Adapted j q e b) (t' : Adapted j q e' b')
    (l : LineFrame T U) (l' : LineFrame T O) (m : ℕ) [Nonempty O] :
    Function.Injective ((symPow V m ⊗ T).presheaf.map f.op) := by
  intro s y r
  obtain ⟨a,c,z,p⟩ := overlap f h k t t' l l' m
  obtain ⟨v,rfl⟩ := (localForm h b l m).surjective s
  obtain ⟨w,rfl⟩ := (localForm h b l m).surjective y
  rw [p,p] at r
  have d := congrArg (fun x => (↑a⁻¹ : Γ(X,O)) • x) ((localForm k b' l' m).injective r)
  simp only [← mul_smul,Units.inv_mul,one_smul] at d
  have g := (shift_equiv c z m).1 d
  exact congrArg (localForm h b l m) (funext fun i => map_injective_of_isIntegral X f
    (congrFun g i))

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
