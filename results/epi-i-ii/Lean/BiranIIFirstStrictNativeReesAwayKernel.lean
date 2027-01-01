import BiranIIFirstStrictNativeReesDegreeKernel
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-! On the true degree-one away chart of the first polynomial Rees
construction, the kernel of the same strict specialization is the
single parameter-ratio ideal (τ/pivot). The proof clears powers of
the same pivot and uses the actual positive-degree kernel. No domain
hypothesis or flat-base-change hypothesis is substituted. -/
namespace BiranII.FirstStrictNativeReesAwayKernel
open Polynomial reesAlgebra HomogeneousLocalization
open BiranII.FirstStrictNativeReesRetraction BiranII.FirstStrictNativeReesDegreeKernel
set_option autoImplicit false
noncomputable section
universe u
variable {A : Type u} [CommRing A]
local notation "J" m:arg => (originalFirstStrictPolynomialCentre m)
local notation "G" m:arg => (grade (J m))
local notation "H" m:arg => (grade m)

def originalFirstStrictParameterRatio (m : Ideal A) (z : reesAlgebra (J m))
    (hz : z ∈ (G m) 1) : Away (G m) z :=
  Away.mk (G m) hz 1 (originalFirstStrictDegreeOneParameter m)
    (by simpa using original_first_strict_degree_one_parameter_mem m)

theorem actual_original_first_strict_rees_away_kernel (m : Ideal A)
    (z : reesAlgebra (J m)) (hz : z ∈ (G m) 1) :
    RingHom.ker (Away.map (originalFirstStrictReesSpecialize m) z) =
      Ideal.span {originalFirstStrictParameterRatio m z hz} := by
  let f : G m →+*ᵍ H m := originalFirstStrictReesSpecialize m
  let τ := originalFirstStrictDegreeOneParameter m
  let ξ := originalFirstStrictParameterRatio m z hz
  change RingHom.ker (Away.map f z) = Ideal.span {ξ}
  apply le_antisymm
  · intro x hx
    change Away.map f z x = 0 at hx
    obtain ⟨n,a,ha,hxA⟩ := Away.mk_surjective (G m) hz x
    rw [← hxA] at hx
    have hEq := congrArg (fun v : Away (H m) (f z) => v.val) hx
    rw [Away.map_mk,Away.val_mk,val_zero,Localization.mk_eq_mk'_apply] at hEq
    obtain ⟨⟨s,l,hs⟩,hKill⟩ :=
      (IsLocalization.mk'_eq_zero_iff (S := Localization.Away (f z)) _ _).mp hEq
    change s * f a = 0 at hKill
    change f z ^ l = s at hs
    have hKill' : f a * f z ^ l = 0 := by
      rw [mul_comm,hs]
      exact hKill
    have hk : f (a * z^(l+1)) = 0 := by
      rw [map_mul,map_pow,pow_succ,← mul_assoc,hKill',zero_mul]
    have ha' : a * z^(l+1) ∈ (G m) ((n+(l+1)) • (1 : ℕ)) := by
      rw [add_smul]
      exact SetLike.mul_mem_graded ha (SetLike.pow_mem_graded (l+1) hz)
    have hDeg : a * z^(l+1) ∈ (G m) ((n+l)+1) := by
      simpa [Nat.add_assoc] using ha'
    obtain ⟨b,hb,he⟩ := actual_original_first_strict_rees_degree_kernel_factor m (n+l)
      (a * z^(l+1)) hDeg hk
    have hFactor : τ * b = a * z^(l+1) := he
    let y : Away (G m) z := Away.mk (G m) hz (n+l) b (by simpa using hb)
    apply Ideal.mem_span_singleton.mpr
    refine ⟨y,?_⟩
    calc
      x = Away.mk (G m) hz n a ha := hxA.symm
      _ = Away.mk (G m) hz (n+(l+1)) (a*z^(l+1)) ha' :=
        (Away.mk_mul_pow_cancel hz n (l+1) ha ha').symm
      _ = ξ * y := by
        apply HomogeneousLocalization.val_injective
        have hden : (⟨z^(n+(l+1)),n+(l+1),rfl⟩ : Submonoid.powers z) =
            ⟨z^1,1,rfl⟩ * ⟨z^(n+l),n+l,rfl⟩ := by
          apply Subtype.ext
          change z^(n+(l+1)) = z^1*z^(n+l)
          rw [← pow_add]
          congr 1
          omega
        simp only [ξ,y,originalFirstStrictParameterRatio,HomogeneousLocalization.val_mul,Away.val_mk]
        rw [Localization.mk_mul,hden]
        change Localization.mk (a * z^(l+1))
          (⟨z^1,1,rfl⟩ * ⟨z^(n+l),n+l,rfl⟩ : Submonoid.powers z) =
          Localization.mk (τ * b)
          (⟨z^1,1,rfl⟩ * ⟨z^(n+l),n+l,rfl⟩ : Submonoid.powers z)
        rw [hFactor]
  · apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    change Away.map f z ξ = 0
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_zero]
    change (Away.map f z (Away.mk (G m) hz 1 τ
      (by simpa using original_first_strict_degree_one_parameter_mem m))).val = 0
    rw [Away.map_mk,Away.val_mk]
    have hτ : f τ = 0 := original_first_strict_degree_one_parameter_maps_zero m
    rw [hτ,Localization.mk_zero]

theorem actual_original_first_strict_rees_away_surjective (m : Ideal A)
    (z : reesAlgebra (J m)) (hz : z ∈ (G m) 1) :
    Function.Surjective (Away.map (originalFirstStrictReesSpecialize m) z) :=
  Away.map_surjective (fun a => ⟨originalFirstStrictReesSection m a,
    original_first_strict_rees_specialize_section m a⟩) hz
end
end BiranII.FirstStrictNativeReesAwayKernel
