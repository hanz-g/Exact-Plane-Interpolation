import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerOrderedData
import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCommonDefsTau

/-! Actual native same corrected residual modulo τ, otherwise generic small ring calculation. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open EPIOneMarkedRees HomogeneousLocalization BiranII
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
private theorem reduce_residual {R T : Type u} [CommRing R] [CommRing T]
    (ρ : R →+* T) (a f u g τ H : R)
    (hτ : ρ τ=0) (h : a*f-u^2*g=τ*H) :
    ρ a*ρ f=(ρ u)^2*ρ g := by
  apply sub_eq_zero.mp
  calc
    _ = ρ (a*f-u^2*g) := by simp only [map_sub,map_mul,map_pow]
    _ = ρ (τ*H) := congrArg ρ h
    _ = 0 := by rw [map_mul,hτ,zero_mul]

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev ρ (A : D K) := originalCobleDVRSecondAffineReduction K (v K) (U K A)
private abbrev s (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
private abbrev u₀ := originalCobleDVRActualGammaAFrameNativeRadius K
private abbrev F₀ := originalCobleDVRActualGammaAFrameNativeF K
private abbrev τ := originalCobleDVRActualGammaAFrameNativeTau K

theorem originalCobleDVRActualGammaA_finite_native_old_residual_equation
    (A : D K) (q : Q K A) :
    ρ K A (s K A A.α)*ρ K A (s K A (F₀ K)) =
      (ρ K A (s K A (u₀ K)))^2*ρ K A q.s.val := by
  let W := U K A
  let R := Γ(Y K,W.val)
  let ρ₀ := ρ K A
  let a : R := originalCobleDVRSecondAffineTau K (v K) W
  let g := A.α*A.g+A.b*τ K
  let h := A.α*A.H-(u₀ K)^2*A.b
  have ha : ρ₀ a=0 := RingHom.mem_ker.mp
    ((congrArg (fun I : Ideal R => a∈I)
      (originalCobleDVRSecondAffineReduction_kernel K (v K) W)).mpr
        (Ideal.subset_span (Set.mem_singleton a)))
  have hq : q.s.val=s K A g := q.hs
  have hR : s K A A.α*s K A (F₀ K)-(s K A (u₀ K))^2*s K A g=a*s K A h :=
    originalCobleDVRActualGammaAFrameUnitSection_actual_residual K A
  have he := reduce_residual ρ₀ (s K A A.α) (s K A (F₀ K)) (s K A (u₀ K))
    (s K A g) a (s K A h) ha hR
  exact he.trans (congrArg (fun z : R => (ρ₀ (s K A (u₀ K)))^2*ρ₀ z) hq.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
