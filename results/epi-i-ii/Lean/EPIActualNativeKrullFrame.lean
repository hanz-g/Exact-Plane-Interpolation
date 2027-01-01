import EPIActualOpenModuleCompatibleBasis
import EPIActualPrincipalScalarGluing
import Mathlib.RingTheory.Filtration

/-! Read the actual value of a native morphism on a framed open. A
nonunit scalar on a Noetherian domain of sections has zero intersection
of powers, hence infinitely divisible morphisms vanish on this open. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenModuleFrame EPI.ActualPrincipalSpecialization
open scoped AlgebraicGeometry

namespace EPI.ActualNativeKrullFrame
universe u
variable {X : Scheme.{u}}

/-- The local coefficient test only uses the genuine target frame and
Krull intersection in the affine section ring; it needs no global
finite generation or completeness of the native Hom. -/
theorem native_hom_value_eq_zero_of_scalar_powers {A B : X.Modules}
    (U : X.Opens) [IsNoetherianRing Γ(X,U)] [IsDomain Γ(X,U)]
    (eB : (show U.toScheme.Modules from SheafOfModules.unit U.toScheme.ringCatSheaf) ≅ B.restrict U.ι)
    (r : Γ(X,⊤)) (hr : ¬ IsUnit (X.presheaf.map U.leTop.op r))
    (a : A ⟶ B) (s : Γ(A,U))
    (h : ∀ n : ℕ, ∃ b : A ⟶ B, b ≫ B.globalSectionsSmul (r ^ n) = a) :
    a.app U s = 0 := by
  let c : Γ(X,U) := X.presheaf.map U.leTop.op r
  let J : Ideal Γ(X,U) := Ideal.span ({c} : Set Γ(X,U))
  have hJ : J ≠ ⊤ := fun he => hr (Ideal.span_singleton_eq_top.mp he)
  let z := B.presheaf.map (homOfLE (le_rfl : U ≤ U)).op (ambientCompatibleFrameSection B U eB)
  have hZ : Function.Bijective (fun x : Γ(X,U) => x • z) :=
    ambientCompatibleFrameSection_bijective B U eB U le_rfl
  obtain ⟨x,hx⟩ := hZ.surjective (a.app U s)
  have hPow (n : ℕ) : x ∈ J ^ n := by
    obtain ⟨b,hb⟩ := h n
    obtain ⟨y,hy⟩ := hZ.surjective (b.app U s)
    have hP : X.presheaf.map U.leTop.op (r ^ n) = c ^ n :=
      map_pow (X.presheaf.map U.leTop.op).hom r n
    have hComp : (b ≫ B.globalSectionsSmul (r ^ n)).app U s =
        (B.globalSectionsSmul (r ^ n)).app U (b.app U s) := rfl
    have hEval : (c ^ n * y) • z = a.app U s :=
      (mul_smul (c ^ n) y z).trans
        ((congrArg (fun w : Γ(B,U) => c ^ n • w) hy).trans
          ((congrArg (fun t : Γ(X,U) => t • b.app U s) hP.symm).trans
            ((native_scalar_app_eq_smul B (r ^ n) U (b.app U s)).symm.trans
              (hComp.symm.trans (congrArg (fun f : A ⟶ B => f.app U s) hb)))))
    have he : x = c ^ n * y := hZ.injective (hx.trans hEval.symm)
    have hm : x ∈ Ideal.span ({c ^ n} : Set Γ(X,U)) :=
      Ideal.mem_span_singleton.mpr ⟨y,he⟩
    have hJP : J ^ n = Ideal.span ({c ^ n} : Set Γ(X,U)) :=
      Ideal.span_singleton_pow c n
    exact hJP.symm ▸ hm
  have he : (⨅ n : ℕ, J ^ n) = ⊥ := Ideal.iInf_pow_eq_bot_of_isDomain J hJ
  have hMem : x ∈ (⨅ n : ℕ, J ^ n) := Ideal.mem_iInf.mpr hPow
  have hZero : x = 0 := Ideal.mem_bot.mp (he ▸ hMem)
  exact hx.symm.trans ((congrArg (fun c₀ : Γ(X,U) => c₀ • z) hZero).trans (zero_smul _ _))

end EPI.ActualNativeKrullFrame
