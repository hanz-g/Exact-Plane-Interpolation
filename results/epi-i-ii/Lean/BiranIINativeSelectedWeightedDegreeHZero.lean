import BiranIINativeWeightedBlowupHZero

/-! On the same selected vertical projection p, the actual
degree d positive or negative plane twist is pulled back through the
same w and tensored with the actual weighted exceptional ideal H.
Its H0 is exactly the kernel of the same weighted marked restriction
tuple. Integer d includes k_i-1 when k_i=0. -/
namespace BiranII.NativeSelectedWeightedDegreeHZero
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open EPI.ActualSiteTensorSection
open BiranII.NativeWeightedBlowupHZero BiranII.NativeWeightedLineKernel
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u v

theorem actual_native_selected_weighted_degree_hZero
    (k : Type u) [Field k] {X E : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [E.Over (Spec (CommRingCat.of k))]
    (p : X ⟶ E) [p.IsOver (Spec (CommRingCat.of k))]
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (H : X.IdealSheafData) (K : E.IdealSheafData)
    (eH : (pushforward p).obj H.sheaf ≅ K.sheaf)
    {ι : Type v} (s : Finset ι) (J : ι → E.IdealSheafData) (n : ι → ℕ)
    (hK : K = ∏ a ∈ s, J a ^ n a)
    (hd : Pairwise (fun a b => Disjoint ((J a).support : Set ↥E) ((J b).support : Set ↥E)))
    (d : ℤ) :
    let Q := (pullback w).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) d)
    let L := siteTensor ((pullback p).obj Q) H.sheaf
    Nonempty (Γ(L,⊤) ≃ₗ[k] LinearMap.ker (nativeGroundWeightedTupleEval k s J n Q)) := by
  intro Q L
  let PP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
  let xs : Option (Fin 2) → MvPolynomial (Option (Fin 2)) k := MvPolynomial.X
  have hxs (j : Option (Fin 2)) : xs j ∈ PP 1 := MvPolynomial.X_mem_homogeneousSubmodule j
  have hcov : (⨆ j, Proj.basicOpen PP (xs j)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top PP xs (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le
  have hT : HasNativeCofinalFrames (Proj.twistingSheaf PP d) :=
    proj_hasNativeCofinalFrames xs hxs hcov d
  have hQ : HasNativeCofinalFrames Q := pullback_hasNativeCofinalFrames w _ hT
  exact actual_native_weighted_blowup_hZero k p Q hQ H K L (Iso.refl _) eH s J n hK hd

end
end BiranII.NativeSelectedWeightedDegreeHZero
