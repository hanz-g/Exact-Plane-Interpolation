import EPIPaperISexticOriginalCobleDVRSecondNativeWDetection
import EPIPaperISexticOriginalCobleDVRSecondEveryOpenTauRegular
import EPIActualPrincipalNativeHomKernel

/-! Genuine native extending morphisms on the original second family:
the kernel of direct restriction to its original W is exactly
multiplication by its original τ, once the real old/W geometry and
old module comparisons have been supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualPrincipalSpecialization
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev Z := OriginalCobleDVRSecondCentralFibre K v
private abbrev i := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev τ := originalCobleDVRSecondGlobalParameter K v

/-- The named coefficient τ dies on its actual principal fibre. -/
theorem originalCobleDVRSecond_actual_parameter_dies :
    (i K v).appTop (τ K v) = 0 := by
  let _ : IsClosedImmersion (i K v) := originalCobleDVRSecondCentralToGlobal_isClosedImmersion K v
  apply (i K v).mem_ker_sections_iff.mp
  apply (i K v).ker.mem_sections_of_forall_affineOpens
  intro U k
  have hk : k = U.val.leTop := Subsingleton.elim _ _
  rw [hk,originalCobleDVRSecondCentral_affine_kernel_eq_span_parameter K v U]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- Exact τ kernel for the two genuine successive restrictions to W,
with the original old-side module comparisons as inputs. -/
theorem originalCobleDVRSecond_native_restriction_to_W_kernel_is_tau
    (D : OriginalCobleDVRSecondClosedUnionData K v) (d : ℕ) (hd : d < 6) (t : ℕ)
    {A B : (X K v).Modules}
    (hB : HasNativeCofinalFrames B)
    (hZ : HasNativeCofinalFrames ((pullback (i K v)).obj B))
    (eA : (pullback D.iX).obj ((pullback (i K v)).obj A) ≅
      ((originalCobleOldExceptionalIdeal K)^t).sheaf)
    (eB : (pullback D.iX).obj ((pullback (i K v)).obj B) ≅
      (pullback (originalCobleGluedOldProjection K)).obj
        (Proj.twistingSheaf (planeGrade K) (d : ℤ)))
    (a : A ⟶ B) :
    (pullback (w K v)).map ((pullback (i K v)).map a) = 0 ↔
      ∃ b : A ⟶ B, b ≫ B.globalSectionsSmul (τ K v) = a := by
  let _ : IsClosedImmersion (i K v) := originalCobleDVRSecondCentralToGlobal_isClosedImmersion K v
  let C := pullback (i K v)
  let W := pullback (w K v)
  have hW0 : W.map (0 : C.obj A ⟶ C.obj B) = 0 := by
    simp only [Functor.map_zero]
  constructor
  · intro ha
    have hw : Function.Injective (fun f : C.obj A ⟶ C.obj B => W.map f) :=
      originalCobleDVRSecond_restrict_native_Hom_to_W_injective K v D d hd t hZ eA eB
    have hz : C.map a = 0 := hw (ha.trans hW0.symm)
    exact actual_pullback_native_hom_zero_factor (i K v) hB (τ K v)
      (fun U => originalCobleDVRSecond_everyOpen_tau_regular K v U.val)
      (originalCobleDVRSecondCentral_affine_kernel_eq_span_parameter K v) a hz
  · intro hb
    have hz : C.map a = 0 := actual_pullback_native_hom_zero_of_factor
      (i K v) (τ K v) (originalCobleDVRSecond_actual_parameter_dies K v) a hb
    exact (congrArg (fun f : C.obj A ⟶ C.obj B => W.map f) hz).trans hW0

end EPIPaperISexticProj.E0AlgebraicSpecialization
