import EPIPaperICommonSymmetricInsert

/-! Checking all normalized lifts suffices. This identifies the inverse image of each weighted module under multiplication. -/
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

theorem normalized (a : (ShortComplex.mk j q z).ShortExact)
    (I : X.IdealSheafData) {u : ℕ → ℕ} (d : Monotone u) (s : Γ(symPow V m ⊗ T,⊤)) :
    s ∈ weighted j q I u m T ↔ ∀ (U : X.Opens) (h : IsAffineOpen U) (b : Pair V U),
      Adapted j q (unitFrame U) b → ∀ l : LineFrame T U,
        coords h b l s ∈ flag (I.ideal ⟨U,h⟩) u m := by
  refine ⟨fun r U h b t l => r U h (unitFrame U) b t l,?_⟩
  intro r U h e b t l
  obtain ⟨w,_⟩ := t.projects
  obtain ⟨b',t'⟩ := adapted_exists a h (unitFrame U) w
  exact (restrict_test (𝟙 U) h h t' t l l I d s).mpr
    (restrict_flag I (𝟙 U) h h (r U h b' t' l))

theorem inserted_coords (h : IsAffineOpen U) {b : Pair V U}
    (d : Adapted j q (unitFrame U) b)
    (l : LineFrame T U) (s : Γ(symPow V m ⊗ T,⊤)) :
    coords h b l ((insert j m T).app ⊤ s) = appendZero (coords h b l s) := by
  unfold coords
  apply (LinearEquiv.symm_apply_eq _).mpr
  rw [← Hom.naturality_apply]
  have p := congrArg ((insert j m T).app U) (reconstruct h b l s).symm
  exact p.trans (insert_at h d l (coords h b l s))

theorem insert_iff (a : (ShortComplex.mk j q z).ShortExact) (I : X.IdealSheafData)
    {u : ℕ → ℕ} (d : Monotone u) (s : Γ(symPow V m ⊗ T,⊤)) :
    (insert j m T).app ⊤ s ∈ weighted j q I u (m+1) T ↔ s ∈ weighted j q I u m T := by
  rw [normalized a I d,normalized a I d]
  refine forall_congr' fun U => forall_congr' fun h => forall_congr' fun b =>
    forall_congr' fun t => forall_congr' fun l => ?_
  rw [inserted_coords h t l,flag,append_filtered]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
