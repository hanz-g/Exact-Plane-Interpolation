import EPIPaperIStrictConeInterior

/-! An effective translation can only increase dimension. No assumptions on the field or the positions are needed. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
variable {ι : Type*} [Fintype ι] {K L : Type*} [Field K] [Field L] {p : ι → K × K}
  {m b : ι → ℕ} {d t k : ℕ} {w y : ι → ℝ} {ε : ℝ → ℝ}

open EPI.PolynomialJet EPIOneMarkedRees MvPolynomial Module LinearMap

omit [Fintype ι] in
theorem multiply_into (l : 0 < planeDim b p (d+1)) (m : ι → ℕ) (t : ℕ) :
    planeDim m p (t+1) ≤ planeDim (m+b) p (t+d+1) := by
  obtain ⟨f,h,u⟩ := PlaneProduct.pos_iff.mp l
  have f₀ := (mem_system _ _ _ _).mp h
  rw [← system_dimension, ← system_dimension]
  let _ : Module.Finite K (system (m+b) p (t+d)) :=
    Module.Finite.equiv (systemEquiv _ _ _)
  have r (x : system m p t) : f * x.val ∈ system (m+b) p (t+d) := by
    obtain ⟨z,a⟩ := (mem_system _ _ _ _).mp x.property
    rw [mem_system]
    refine ⟨(totalDegree_mul _ _).trans ?_,fun i => ?_⟩
    · exact (Nat.add_le_add f₀.1 z).trans_eq (Nat.add_comm _ _)
    rw [Pi.add_apply,pow_add,mul_comm f]
    exact Ideal.mul_mem_mul (a i) (f₀.2 i)
  let M : system m p t →ₗ[K] system (m+b) p (t+d) :=
    ((mulLeft K f).domRestrict _).codRestrict _ r
  have inj : Function.Injective M := fun _ _ e =>
    Subtype.ext (mul_left_cancel₀ u (congrArg Subtype.val e))
  exact finrank_le_finrank_of_injective inj

omit [Fintype ι] in
theorem power_shift (l : 0 < planeDim b p (d+1)) (m : ι → ℕ) (t k : ℕ) :
    planeDim m p (t+1) ≤ planeDim (fun i => m i+k*b i) p (t+k*d+1) := by
  have h : 0 < planeDim (fun i => k*b i) p (k*d+1) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      PlaneProduct.product (fun _ : Fin k => b) (fun _ => d) (fun _ => l)
  exact multiply_into h m t

end
end EPI.Directional
