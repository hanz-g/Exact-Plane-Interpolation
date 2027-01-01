import EPIPaperISexticOriginalCobleDVRNativeFirstOverlap

/-! The genuine common opening of the original first family has an actual point. The product of
its ten first translated axes is a nonzero member of the same centre. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open scoped AlgebraicGeometry BigOperators

universe u

private theorem relative_axis_not_zero {K : Type u} [Field K]
    (p : Marks K) (i : Fin 10) : axis p i 0 ≠ 0 := by
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1
  have hd : d ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  intro h
  have he := congrArg (fun f : Plane K => f.coeff d) h
  have hz : ((0 : Plane K).coeff d) = 0 := by simp
  rw [hz] at he
  change (((MvPolynomial.X 0 : Plane K) -
    MvPolynomial.C (EPIOneMarkedRees.markCoordinate (p i) 0)).coeff d) = 0 at he
  rw [AddMonoidAlgebra.coeff_sub_apply, MvPolynomial.coeff_C_of_ne_zero hd, sub_zero] at he
  exact one_ne_zero ((MvPolynomial.coeff_X_same (R := PowerSeries K) (0 : Fin 2)).symm.trans he)

private theorem relative_center_has_nonzero_element {K : Type u} [Field K] (p : Marks K) :
    ∃ f : Plane K, f ∈ center p ∧ f ≠ 0 := by
  let f : Plane K := ∏ i : Fin 10, axis p i 0
  refine ⟨f, Ideal.mem_iInf.mpr fun i => ?_, Finset.prod_ne_zero_iff.mpr fun i _ => ?_⟩
  · exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem (fun j : Fin 10 => axis p j 0)
        (Finset.mem_univ i)) (axis_mem_mark p i 0)
  · exact relative_axis_not_zero p i

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private theorem originalCobleDVRNativeBaseOverlap_eq (x : Spec (CommRingCat.of (Plane K))) :
    x ∈ originalCobleDVRNativeBaseOverlap K v ↔
      x ∉ PrimeSpectrum.zeroLocus (center (originalCobleDVRMarkedArc K v) : Set (Plane K)) := by
  let A : CommRingCat := CommRingCat.of (Plane K)
  let B : Scheme := Spec A
  let P : Scheme := originalCobleDVRPlane K
  let a : B ⟶ P := originalCobleDVRPlaneParameterization K
  let I : P.IdealSheafData := originalCobleDVRProjectiveCenter K v
  let J : Ideal (Plane K) := center (originalCobleDVRMarkedArc K v)
  let W : B.affineOpens := ⟨⊤, isAffineOpen_top B⟩
  let L : Ideal Γ(B, ⊤) := (I.comap a).ideal W
  have hSupport : ((I.comap a).support : Set B) = a ⁻¹' (I.support : Set P) :=
    congrArg (fun Z : TopologicalSpace.Closeds B => (Z : Set B))
      (Scheme.IdealSheafData.support_comap I a)
  have hLocal : ((I.comap a).support : Set B) = B.zeroLocus (U := ⊤) L :=
    Set.ext fun y => Scheme.IdealSheafData.mem_support_iff_of_mem
      (I := I.comap a) (U := W) (show y ∈ W.val from Set.mem_univ y)
  let e : Plane K →+* Γ(B, ⊤) := (Scheme.ΓSpecIso A).inv.hom
  have hJ : e ⁻¹' (L : Set Γ(B, ⊤)) = (J : Set (Plane K)) :=
    congrArg (fun E : Ideal (Plane K) => (E : Set (Plane K)))
      (originalCobleDVRProjectiveCenter_X₀_ring K v)
  have hΓ : B.zeroLocus (U := ⊤) L = PrimeSpectrum.zeroLocus (J : Set (Plane K)) :=
    (AlgebraicGeometry.Spec_zeroLocus (R := A) (L : Set Γ(B, ⊤))).trans
      (congrArg PrimeSpectrum.zeroLocus hJ)
  have hSet : a ⁻¹' (I.support : Set P) = PrimeSpectrum.zeroLocus (J : Set (Plane K)) :=
    hSupport.symm.trans (hLocal.trans hΓ)
  change x ∉ a ⁻¹' (I.support : Set P) ↔ x ∉ PrimeSpectrum.zeroLocus (J : Set (Plane K))
  exact Iff.of_eq (congrArg (fun U : Set B => x ∉ U) hSet)

theorem originalCobleDVRNativeReesOverlap_nonempty :
    Nonempty (originalCobleDVRNativeReesOverlap K v).toScheme := by
  let x : PrimeSpectrum (Plane K) := ⟨⊥, inferInstance⟩
  obtain ⟨s,hs,hs₀⟩ := relative_center_has_nonzero_element (originalCobleDVRMarkedArc K v)
  have hx : x ∉ PrimeSpectrum.zeroLocus
      (center (originalCobleDVRMarkedArc K v) : Set (Plane K)) := by
    intro hz
    exact hs₀ (Ideal.mem_bot.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp hz hs))
  let y : (originalCobleDVRNativeBaseOverlap K v).toScheme :=
    ⟨x,(originalCobleDVRNativeBaseOverlap_eq K v x).mpr hx⟩
  let f := originalCobleDVRNativeOverlapProjection K v
  let _ : IsIso f := originalCobleDVRNativeOverlapProjection_isIso K v
  exact ⟨(inv f) y⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
