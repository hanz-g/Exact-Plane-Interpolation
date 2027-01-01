import EPIPaperIMarkedSmoothStalk

/-! Evaluation and lifting at a rational point, including all dual-number velocities. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
variable {K P Q : Type*} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

attribute [local instance] RingHom.ker_isPrime

variable (ρ : P →+* K)

def value : Local ρ →+* K :=
  IsLocalization.lift (M:=(RingHom.ker ρ).primeCompl) (g:=ρ)
    (fun x => isUnit_iff_ne_zero.mpr x.2)

@[simp] theorem value_map (x : P) : value ρ (algebraMap P (Local ρ) x) = ρ x :=
  IsLocalization.lift_eq _ _

theorem unit (x : Local ρ) (s : Function.Surjective ρ) (h : value ρ x ≠ 0) :
    IsUnit x := by
  have r : Function.Surjective (value ρ) := by
    intro y
    obtain ⟨a,rfl⟩ := s y
    exact ⟨_,value_map ρ a⟩
  exact not_not.mp fun n => h (show x ∈ RingHom.ker (value ρ) by
    rw [ker_eq_maximalIdeal _ r]; exact n)

theorem lift_motion (w : P →+* D K) (hw : ∀ x, (w x).fst = ρ x) :
    ∃ l : Local ρ →+* D K, (∀ x, l (algebraMap P (Local ρ) x) = w x) ∧
      ∀ x, (l x).fst = value ρ x := by
  have z : ∀ a : (RingHom.ker ρ).primeCompl, IsUnit (w a) :=
    fun a => (dual_thick K).unit _ (fun b => a.2 ((hw a).symm.trans b))
  let l : Local ρ →+* D K := IsLocalization.lift z
  have q : ∀ x : P, l (algebraMap P (Local ρ) x) = w x := IsLocalization.lift_eq z
  have e : (red K).comp l = value ρ := by
    apply IsLocalization.ringHom_ext (RingHom.ker ρ).primeCompl
    ext x
    change (l (algebraMap P (Local ρ) x)).fst = value ρ (algebraMap P (Local ρ) x)
    rw [q,hw,value_map]
  exact ⟨l,q,fun x => DFunLike.congr_fun e x⟩

end
end EPI.Incidence.Coble.MarkedSmooth
