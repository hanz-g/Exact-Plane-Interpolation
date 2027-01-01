import EPIPaperICommonSymmetricOnGlobals

/-! For a monotone profile it suffices to test one affine open containing the support, also for a nonreduced vanishing ideal. -/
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

variable [D.IsQuasicoherent] [W.IsQuasicoherent] {z : j ≫ q = 0}

theorem one_chart (a : (ShortComplex.mk j q z).ShortExact)
    (h : IsAffineOpen U) {e : LineFrame D U} (t : Adapted j q e b) (l : LineFrame T U)
    (I : X.IdealSheafData) (p : (I.support : Set X) ⊆ U) {u : ℕ → ℕ}
    (d : Monotone u) (s : Γ(symPow V m ⊗ T,⊤)) :
    Allowed j q I u s ↔ coords h b l s ∈ flag (I.ideal ⟨U,h⟩) u m := by
  refine ⟨fun v => v U h e b t l,?_⟩
  intro g O k e' b' t' l' i
  apply local_power I k _ _
  intro x hx xo
  obtain ⟨r,r',eq,v⟩ := exists_basicOpen_le_affine_inter h k x ⟨p hx,xo⟩
  let A := X.basicOpen r
  have a₀ : IsAffineOpen A := h.basicOpen r
  let f : A ⟶ U := homOfLE (X.basicOpen_le r)
  let f' : A ⟶ O := homOfLE (show X.basicOpen r ≤ O by rw [eq]; exact X.basicOpen_le _)
  obtain ⟨w,_⟩ := t.projects
  obtain ⟨b₀,t₀⟩ := adapted_exists a a₀ (e.restrict f) (w.restrict f)
  have y := (restrict_test f h a₀ t t₀ l (l.restrict f) I d s).mpr (restrict_flag I f h a₀ g)
  have y' := (restrict_test f' k a₀ t' t₀ l' (l.restrict f) I d s).mp y
  exact ⟨A,a₀,f',v,y' i⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
