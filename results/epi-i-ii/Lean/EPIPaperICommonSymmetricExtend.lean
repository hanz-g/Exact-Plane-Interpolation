import EPIPaperICommonSymmetricOverlapTest

/-! Global extension from a fixed dense chart can be checked separately at each missing point. Local sections need agree only on one nonempty subopen. -/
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

def RegularAt (s : Γ(T,U)) (x : X) : Prop :=
  ∃ (O : X.Opens) (_ : x ∈ O) (t : Γ(T,O)), Agree t s

theorem agree_self (s : Γ(T,U)) (i : O ⟶ U) (n : Nonempty O) :
    Agree (T.presheaf.map i.op s) s :=
  ⟨O,n,𝟙 O,i,nested T s i (𝟙 O) i⟩

theorem regular_inside (s : Γ(T,U)) {x : X} (h : x ∈ U) : RegularAt s x :=
  ⟨U,h,_,agree_self s (𝟙 U) ⟨⟨x,h⟩⟩⟩

theorem glue [IsIntegral X] (h : Detects T) (s : Γ(T,U))
    (k : ∀ x : X, RegularAt s x) :
    ∃! t : Γ(T,⊤), T.presheaf.map U.leTop.op t = s := by
  choose O hx v a using k
  let F : TopCat.Sheaf Ab X := ⟨T.presheaf,T.isSheaf⟩
  have c : (⊤ : X.Opens) ≤ ⨆ x, O x :=
    fun x _ => Opens.mem_iSup.mpr ⟨x,hx x⟩
  have r : TopCat.Presheaf.IsCompatible T.presheaf O v :=
    fun i j => ((a i).trans (a j).symm).overlap h _ _
  obtain ⟨t,g,_⟩ := F.existsUnique_gluing' O ⊤ (fun x => (O x).leTop) c v r
  let x := genericPoint X
  have e : Agree t s := by
    obtain ⟨A,n,i,j,p⟩ := a x
    exact ⟨A,n,i ≫ (O x).leTop,j,(nested T t _ i _).symm.trans
      ((congrArg (T.presheaf.map i.op) (g x)).trans p)⟩
  have d : T.presheaf.map (𝟙 U).op s = s :=
    (congrArg (fun f => (ConcreteCategory.hom f) s) (T.presheaf.map_id (op U)))
  have eq := (e.overlap h U.leTop (𝟙 U)).trans d
  obtain ⟨A,⟨y⟩,_,j,_⟩ := e
  exact ⟨t,eq,fun u p => h U.leTop ⟨⟨y.val,j.le y.property⟩⟩ (p.trans eq.symm)⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
