import BiranIISelectedOriginalWeightedJetDefects

/-! Thin arbitrary finite-label adapter on the same native projective
plane. It identifies the weighted native BASE line with the full original
atSites kernel. An actual ordinary marked blowup geometry supplies the
same base-line sections equivalence separately. No alternative blowup,
mark, field, or matrix. -/
namespace EPI.ActualArbitraryMarkedPlaneBaseHZero
open AlgebraicGeometry CategoryTheory Scheme.Modules
open BiranII BiranII.NativeWeightedLineKernel BiranII.SelectedOriginalWeightedJetDefects
open BiranII.OriginalTauFirstPlaneLabels EPIOneMarkedRees
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

theorem atSites_kernel_univ_subtype
    (k : Type u) [Field k] {ι : Type v} [Fintype ι]
    (n : ι → ℕ) (p : ι → k × k) (d : ℕ) :
    LinearMap.ker (BiranII.atSites
      (fun a : (Finset.univ : Finset ι) => n a.val)
      (fun a : (Finset.univ : Finset ι) => p a.val) d) =
    LinearMap.ker (BiranII.atSites n p d) := by
  classical
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    funext i
    exact congrFun h (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset ι))
  · intro h
    funext i
    exact congrFun h i.val

theorem actual_arbitrary_marked_plane_base_hZero
    (k : Type u) [Field k] (D : ℕ)
    {E : Scheme.{u}} [E.Over (Spec (CommRingCat.of k))]
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)) [IsIso w]
    (hGround : w ≫ Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) =
      CategoryTheory.over E (Spec (CommRingCat.of k)))
    {ι : Type v} [Fintype ι]
    (m : ι → (Spec (CommRingCat.of k) ⟶ E)) (p : ι → k × k) (n : ι → ℕ)
    (hc : ∀ a, IsClosedImmersion (m a))
    (hm : ∀ a, m a ≫ (w ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (p a)))) ≫ xZeroParameterization k)
    (hd : Pairwise (fun a b => Disjoint (((m a).ker).support : Set ↥E)
      (((m b).ker).support : Set ↥E))) :
    let Q := (pullback w).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (D : ℤ))
    let K : E.IdealSheafData := ∏ a ∈ (Finset.univ : Finset ι), (m a).ker ^ n a
    Nonempty (Γ(siteTensor Q K.sheaf,⊤) ≃ₗ[k] LinearMap.ker (BiranII.atSites n p (D+1))) ∧
      Module.finrank k Γ(siteTensor Q K.sheaf,⊤) = BiranII.planeDim n p (D+1) := by
  classical
  intro Q K
  let PP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
  let xs : Option (Fin 2) → MvPolynomial (Option (Fin 2)) k := MvPolynomial.X
  have hxs (j : Option (Fin 2)) : xs j ∈ PP 1 := MvPolynomial.X_mem_homogeneousSubmodule j
  have hcov : (⨆ j, Proj.basicOpen PP (xs j)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top PP xs (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le
  have hT : HasNativeCofinalFrames (Proj.twistingSheaf PP (D : ℤ)) :=
    proj_hasNativeCofinalFrames xs hxs hcov (D : ℤ)
  have hQ : HasNativeCofinalFrames Q := pullback_hasNativeCofinalFrames w _ hT
  obtain ⟨eBase, _⟩ := actual_native_finite_weighted_line_kernel k
    (Finset.univ : Finset ι) (fun a => (m a).ker) n K rfl hd Q hQ
  obtain ⟨⟨eJet⟩,_⟩ := actual_selected_original_weighted_jet_defects k D w hGround
    (Finset.univ : Finset ι) m p n hc hm
  let eLabels :
      LinearMap.ker (BiranII.atSites (fun a : (Finset.univ : Finset ι) => n a.val)
        (fun a : (Finset.univ : Finset ι) => p a.val) (D+1)) ≃ₗ[k]
      LinearMap.ker (BiranII.atSites n p (D+1)) :=
    LinearEquiv.ofEq _ _ (atSites_kernel_univ_subtype k n p (D+1))
  let e := eBase.trans (eJet.trans eLabels)
  exact ⟨⟨e⟩, by simpa only [BiranII.planeDim] using e.finrank_eq⟩

end
end EPI.ActualArbitraryMarkedPlaneBaseHZero
