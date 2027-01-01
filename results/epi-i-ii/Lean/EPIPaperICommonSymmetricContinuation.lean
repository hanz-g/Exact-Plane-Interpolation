import EPIPaperICommonSymmetricPatch

/-! A binary form at the crossing has a unique continuation in W if it passes the local overlap equations at all missing points. -/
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

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

variable (K : Type u) [Field K] [X.Over (Spec (CommRingCat.of K))]
variable {C A : Chart j q L.obj} {I : X.IdealSheafData} {u : ℕ → ℕ}

def Continues (C : Chart j q T) (v : Fin (m+1) → Γ(X,C.domain)) : Prop :=
  ∀ x : X, x ∉ C.domain →
    ∃ (A : Chart j q T) (_ : x ∈ A.domain) (U : X.Opens) (g : Transition C A U)
      (w : Fin (m+1) → Γ(X,A.domain)),
      shift g.lead g.off (baseMap g.toRef ∘ v) = g.twist • (baseMap g.toLocal ∘ w)

theorem continue_form [IsIntegral X] (a : (ShortComplex.mk j q z).ShortExact)
    (h : (I.support : Set X) ⊆ C.domain) (d : Monotone u)
    (v : Fin (m+1) → Γ(X,C.domain))
    (k : v ∈ flag (I.ideal ⟨C.domain,C.affine⟩) u m) (r : Continues C v) :
    ∃! s : sections K j q I u m L.obj, coords C.affine C.pair C.twist s.val = v := by
  have t : ∀ x : X, RegularAt (C.value v) x := by
    intro x
    by_cases n : x ∈ C.domain
    · exact regular_inside _ n
    obtain ⟨A,p,O,g,w,b⟩ := r x n
    exact ⟨A.domain,p,A.value w,(on_patch a g v w b).symm⟩
  obtain ⟨s,y,l⟩ := glue (detects a L m) _ t
  have eq : coords C.affine C.pair C.twist s = v :=
    (LinearEquiv.symm_apply_eq _).mpr y
  have mem := (one_chart a C.affine C.good C.twist I h d s).mpr (eq.symm ▸ k)
  refine ⟨⟨s,mem⟩,eq,fun t e => Subtype.ext (l t.val ?_)⟩
  exact (LinearEquiv.symm_apply_eq (localForm C.affine C.pair C.twist m)).mp e

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
