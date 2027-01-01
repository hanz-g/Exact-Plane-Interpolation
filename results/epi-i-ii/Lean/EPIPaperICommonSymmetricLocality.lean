import EPIPaperICommonSymmetricDescent

/-! Affine ideal membership is detected near its support. This includes all powers and nonreduced closed subschemes. -/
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

theorem local_ideal (I : X.IdealSheafData) (h : IsAffineOpen U) (s : Γ(X,U))
    (p : ∀ x : X, x ∈ I.support → x ∈ U →
      ∃ (O : X.Opens) (k : IsAffineOpen O) (f : O ⟶ U), x ∈ O ∧
        baseMap f s ∈ I.ideal ⟨O,k⟩) :
    s ∈ I.ideal ⟨U,h⟩ := by
  rw [← I.ker_subschemeι_app,RingHom.mem_ker]
  change I.subschemeι.app U s = 0
  apply TopCat.Presheaf.section_ext I.subscheme.sheaf
  intro x hx
  have y : I.subschemeι x ∈ I.support := by
    exact I.range_subschemeι.subset ⟨x,rfl⟩
  obtain ⟨O,k,f,b,c⟩ := p _ y hx
  rw [← I.ker_subschemeι_app,RingHom.mem_ker] at c
  change I.subschemeι.app O (X.presheaf.map f.op s) = 0 at c
  change I.subscheme.presheaf.germ _ x hx (I.subschemeι.app U s) =
    I.subscheme.presheaf.germ _ x hx 0
  rw [map_zero]
  have d := I.subschemeι.germ_stalkMap_apply O x b (X.presheaf.map f.op s)
  rw [c,map_zero,X.presheaf.germ_res_apply f] at d
  exact (I.subschemeι.germ_stalkMap_apply U x hx s).symm.trans d

theorem local_power (I : X.IdealSheafData) (h : IsAffineOpen U) (s : Γ(X,U)) (n : ℕ)
    (p : ∀ x : X, x ∈ I.support → x ∈ U →
      ∃ (O : X.Opens) (k : IsAffineOpen O) (f : O ⟶ U), x ∈ O ∧
        baseMap f s ∈ (I.ideal ⟨O,k⟩)^n) :
    s ∈ (I.ideal ⟨U,h⟩)^n := by
  cases n with
  | zero => simp
  | succ n => exact local_ideal (I^(n+1)) h s p

theorem restrict_flag (I : X.IdealSheafData) (f : O ⟶ U)
    (h : IsAffineOpen U) (k : IsAffineOpen O) {u : ℕ → ℕ} {s : Fin (m+1) → Γ(X,U)}
    (t : s ∈ flag (I.ideal ⟨U,h⟩) u m) :
    (baseMap f ∘ s) ∈ flag (I.ideal ⟨O,k⟩) u m := by
  intro i
  have b := Ideal.mem_map_of_mem (baseMap f) (t i)
  change _ ∈ ((I.ideal ⟨U,h⟩)^u i.val).map (baseMap f) at b
  rw [Ideal.map_pow,baseMap,I.map_ideal' (U:=⟨O,k⟩) (V:=⟨U,h⟩)] at b
  exact b

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
