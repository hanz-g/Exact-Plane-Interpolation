import EPIPaperISexticOriginalCobleDVRSecondCenterAffinePair
import EPIPaperISexticOriginalCobleDVRFirstEveryOpenTauRegular

/-! The change-of-frame cancellation in the actual first DVR family.
No chosen lift of the quotient scalar is used: two true exceptional
radii differ by an actual coefficient before both reductions. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev A (U : (Y K v).affineOpens) := Γ(Y K v,U.val)
private abbrev τ (U : (Y K v).affineOpens) := originalCobleDVRSecondAffineTau K v U
private abbrev r (U : (Y K v).affineOpens) := originalCobleDVRSecondAffineReduction K v U

theorem originalCobleDVRFirst_residual_correction_mod_radius_squared
    (U : (Y K v).affineOpens) (F u₀ u₁ g₀ g₁ H₀ H₁ : A K v U)
    (hU : Ideal.span (Set.singleton u₀) = Ideal.span (Set.singleton u₁))
    (hR : IsRegular (r K v U u₀))
    (h₀ : F-u₀^2*g₀ = τ K v U * H₀)
    (h₁ : F-u₁^2*g₁-τ K v U*H₁ ∈ Ideal.span (Set.singleton ((τ K v U)^2))) :
    ∃ C : Γ(OriginalCobleGluedOldArm K,(originalCobleDVRSecondAffineOldOpen K v U).val),
      r K v U H₀-r K v U H₁ = (r K v U u₀)^2 * C := by
  let a := τ K v U
  let c := r K v U
  let E : Ideal (A K v U) := Ideal.span (Set.singleton a)
  have hKer : RingHom.ker c = E := originalCobleDVRSecondAffineReduction_kernel K v U
  have hτ : c a = 0 := RingHom.mem_ker.mp
    ((congrArg (fun I : Ideal (A K v U) => a ∈ I) hKer).mpr (Ideal.mem_span_singleton_self a))
  have ha : IsRegular a := originalCobleDVRFirst_everyOpen_tau_regular K v U.val
  obtain ⟨l,hl⟩ := Ideal.mem_span_singleton.mp
    ((congrArg (fun I : Ideal (A K v U) => u₁ ∈ I) hU).mpr (Ideal.mem_span_singleton_self u₁))
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp h₁
  have hs : F-u₁^2*g₁ = a^2*z + a*H₁ := sub_eq_iff_eq_add.mp hz
  have hC : u₀^2*(l^2*g₁-g₀) = a*(H₀-H₁-a*z) := by
    calc
      _ = (F-u₀^2*g₀)-(F-u₁^2*g₁) := by rw [hl]; ring
      _ = a*H₀-(a^2*z+a*H₁) := by rw [h₀,hs]
      _ = _ := by ring
  have hZ : c (l^2*g₁-g₀) = 0 := by
    apply (hR.pow 2).left
    calc
      (c u₀)^2 * c (l^2*g₁-g₀) = c (u₀^2*(l^2*g₁-g₀)) :=
        ((map_mul c _ _).trans (congrArg (fun x => x * c (l^2*g₁-g₀)) (map_pow c _ 2))).symm
      _ = c (a*(H₀-H₁-a*z)) := congrArg c hC
      _ = (c u₀)^2 * 0 := by rw [map_mul,hτ,zero_mul,mul_zero]
  have hK : l^2*g₁-g₀ ∈ E :=
    (congrArg (fun I : Ideal (A K v U) => l^2*g₁-g₀ ∈ I) hKer).mp (RingHom.mem_ker.mpr hZ)
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hK
  have hEq : a*(H₀-H₁-a*z) = a*(u₀^2*b) := by
    calc
      _ = u₀^2*(l^2*g₁-g₀) := hC.symm
      _ = u₀^2*(a*b) := congrArg (fun w => u₀^2*w) hb
      _ = _ := by ring
  have he : H₀-H₁-a*z = u₀^2*b := ha.left hEq
  refine ⟨c b,?_⟩
  simpa only [map_sub,map_mul,map_pow,hτ,zero_mul,sub_zero] using congrArg c he

end EPIPaperISexticProj.E0AlgebraicSpecialization
