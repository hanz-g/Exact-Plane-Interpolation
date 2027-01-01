import EPIPaperISexticOriginalCobleDVRSecondCenterAffinePair

/-! Lift a genuine old Γ generator through the actual old-fibre map of the
same affine U. The only local inputs are the old Cartier generator and
its regularity; the principal τ kernel is proved on the native map. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
local notation "Y" => originalCobleDVRFirstGlued K v
local notation "Old" => OriginalCobleGluedOldArm K
local notation "V" U:arg => originalCobleDVRSecondAffineOldOpen K v U
local notation "τ" U:arg => originalCobleDVRSecondAffineTau K v U

theorem originalCobleDVRSecondAffinePair_of_actual_old_cartier
    (U : (Y).affineOpens) (g₀ : Γ(Old,(V U).val))
    (hΓ : (originalCobleStrictTransformIdeal K).ideal (V U) = Ideal.span (Set.singleton g₀))
    (hReg : Function.Injective (fun x : Γ(Old,(V U).val) => g₀ * x)) :
    ∃ g : Γ(Y,U.val), originalCobleDVRSecondAffineReduction K v U g = g₀ ∧
      (originalCobleDVRSecondCenter K v).ideal U = Ideal.span ({τ U,g} : Set Γ(Y,U.val)) ∧
      ∀ x : Γ(Y,U.val), g*x ∈ Ideal.span (Set.singleton (τ U)) →
        x ∈ Ideal.span (Set.singleton (τ U)) := by
  let A := Γ(Y,U.val)
  let B := Γ(Old,(V U).val)
  let f : A →+* B := originalCobleDVRSecondAffineReduction K v U
  let a : A := τ U
  have hSurj : Function.Surjective f := originalCobleDVRSecondAffineReduction_surjective K v U
  have hKer : RingHom.ker f = Ideal.span (Set.singleton a) :=
    originalCobleDVRSecondAffineReduction_kernel K v U
  have hKerMem (x : A) : x ∈ RingHom.ker f ↔ x ∈ Ideal.span (Set.singleton a) := by
    rw [hKer]
  obtain ⟨b,hb⟩ := hSurj g₀
  refine ⟨b,hb,?_⟩
  constructor
  · have hC : (originalCobleDVRSecondCenter K v).ideal U =
        (Ideal.span (Set.singleton g₀)).comap f :=
      (originalCobleDVRSecondAffineCenter_comap K v U).trans
        (congrArg (fun I => I.comap f) hΓ)
    rw [hC]
    apply le_antisymm
    · intro x hx
      change f x ∈ Ideal.span (Set.singleton g₀) at hx
      obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hx
      obtain ⟨u',hu'⟩ := hSurj u
      have hz : f (x-b*u') = 0 := by rw [map_sub, map_mul, hb, hu', hu, sub_self]
      have hzK : x-b*u' ∈ Ideal.span (Set.singleton a) :=
        (hKerMem _).mp (RingHom.mem_ker.mpr hz)
      obtain ⟨z,hz'⟩ := Ideal.mem_span_singleton.mp hzK
      apply Ideal.mem_span_pair.mpr
      refine ⟨z,u',?_⟩
      rw [mul_comm z a, ← hz', mul_comm u' b, sub_add_cancel]
    · apply Ideal.span_le.mpr
      intro x hx
      obtain hx | hx := Set.mem_insert_iff.mp hx
      · subst x
        have ha : a ∈ RingHom.ker f := (hKerMem a).mpr (Ideal.subset_span (Set.mem_singleton a))
        change f a ∈ Ideal.span (Set.singleton g₀)
        rw [RingHom.mem_ker.mp ha]
        exact zero_mem _
      · have hx' : x = b := Set.mem_singleton_iff.mp hx
        subst x
        change f b ∈ Ideal.span (Set.singleton g₀)
        rw [hb]
        exact Ideal.subset_span (Set.mem_singleton g₀)
  · intro x hx
    have hbx : f (b*x) = 0 := RingHom.mem_ker.mp ((hKerMem _).mpr hx)
    have hx0 : f x = 0 := hReg (by simpa only [map_mul, hb, mul_zero] using hbx)
    exact (hKerMem x).mp (RingHom.mem_ker.mpr hx0)

end EPIPaperISexticProj.E0AlgebraicSpecialization
