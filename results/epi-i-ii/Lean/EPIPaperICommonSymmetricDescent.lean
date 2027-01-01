import EPIPaperICommonSymmetricChange

/-! Full descent equation for section coefficients, including simultaneous changes of the end-line frames and the twist. -/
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

theorem overlap (f : O ⟶ U) (h : IsAffineOpen U) (k : IsAffineOpen O)
    {e : LineFrame D U} {e' : LineFrame D O}
    (t : Adapted j q e b) (t' : Adapted j q e' b') (l : LineFrame T U) (l' : LineFrame T O) (m : ℕ) :
    ∃ (a c : Γ(X,O)ˣ) (z : Γ(X,O)), ∀ v : Fin (m+1) → Γ(X,U),
    (symPow V m ⊗ T).presheaf.map f.op (localForm h b l m v) =
      localForm k b' l' m ((a : Γ(X,O)) • shift (c : Γ(X,O)) z (baseMap f ∘ v)) := by
  obtain ⟨u,c,z,p,y⟩ := change f t t'
  obtain ⟨a,r⟩ := (l.restrict f).ratio l'
  refine ⟨a * u^m,c,z,fun v => ?_⟩
  rw [Units.val_mul,Units.val_pow_eq_pow_val,mul_smul]
  exact (restrict_frame (V:=V) f h k l m (write b m v)).trans
    ((congrArg (frame V k (l.restrict f) m)
      (transfer_scaled (shrink V f) b b' (u : Γ(X,O)) (c : Γ(X,O)) z p y v)).trans
        (twisted_scale k (l.restrict f) l' a r b'
          ((u : Γ(X,O)) ^ m • shift (c : Γ(X,O)) z (baseMap f ∘ v))))

theorem overlap_flag (f : O ⟶ U) (h : IsAffineOpen U) (k : IsAffineOpen O)
    {e : LineFrame D U} {e' : LineFrame D O}
    (t : Adapted j q e b) (t' : Adapted j q e' b')
    (l : LineFrame T U) (l' : LineFrame T O) (J : Ideal Γ(X,O)) {u : ℕ → ℕ} (d : Monotone u)
    (s : Γ(symPow V m ⊗ T,U)) :
    (localForm k b' l' m).symm ((symPow V m ⊗ T).presheaf.map f.op s) ∈ flag J u m ↔
      baseMap f ∘ (localForm h b l m).symm s ∈ flag J u m := by
  obtain ⟨a,c,z,r⟩ := overlap f h k t t' l l' m
  obtain ⟨v,rfl⟩ := (localForm h b l m).surjective s
  rw [r,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,← flag_shift J d c z (baseMap f ∘ v)]
  constructor
  · intro p
    have y := (flag J u m).smul_mem (↑a⁻¹ : Γ(X,O)) p
    rwa [← mul_smul,Units.inv_mul,one_smul] at y
  exact fun p => (flag J u m).smul_mem _ p

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
