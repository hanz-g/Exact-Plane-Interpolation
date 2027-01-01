import EPISharedUniversalAtSitesGenericSpecialization

/-! The exact same labelled Hasse matrix realizes its universal
generic kernel dimension on a nonempty dense principal open of the
literal marked affine parameter ring. Existing rank-minor existence
and generic maximal rank are reused; no numerical rank is computed. -/
noncomputable section
namespace EPIShared.ActualAtSitesMatrix
open BiranII MvPolynomial EPIShared.MarkedRankOpen
set_option autoImplicit false
universe u w
variable (K : Type u) [Field K] {ι : Type w} [Fintype ι]

theorem exists_dense_principal_open_realizing_universal_planeDim
    (n : ι → ℕ) (d : ℕ) :
    ∃ f : GenericMarkRing K (ι := ι), f ≠ 0 ∧
      Dense (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum (GenericMarkRing K (ι := ι)))) ∧
      ∀ (L : Type u) [Field L] (e : K →+* L) (p : ι → L × L),
        (MvPolynomial.eval₂Hom e (components p)) f ≠ 0 →
          planeDim n p d = planeDim n (universalGenericMarks K (ι := ι)) d := by
  let A := universalMatrix ℤ n d
  let r := (A.map (specialize (universalGenericMarks K (ι := ι)))).rank
  obtain ⟨rows,cols,hNZ⟩ :=
    (le_rank_iff_minor (r := r) A (specialize (universalGenericMarks K (ι := ι)))).mp le_rfl
  let f : GenericMarkRing K (ι := ι) := MvPolynomial.map (Int.castRingHom K) ((A.submatrix rows cols).det)
  have hf : f ≠ 0 := by
    intro hz
    apply hNZ
    rw [specialize_universal_generic_marks K,RingHom.comp_apply]
    change algebraMap (GenericMarkRing K (ι := ι)) (GenericMarkField K (ι := ι)) f=0
    rw [hz,map_zero]
  have hη : (⊥ : PrimeSpectrum (GenericMarkRing K (ι := ι)))∈PrimeSpectrum.basicOpen f := by
    rw [PrimeSpectrum.mem_basicOpen]
    change f ∉ (⊥ : Ideal (GenericMarkRing K (ι := ι)))
    simpa only [Ideal.mem_bot] using hf
  refine ⟨f,hf,(PrimeSpectrum.basicOpen f).isOpen.dense ⟨_,hη⟩,?_⟩
  intro L _ e p hp
  have hNZ' : (specialize p) ((A.submatrix rows cols).det)≠0 := by
    rw [specialize_field_extension_factors K e p,RingHom.comp_apply]
    exact hp
  have hLow := (le_rank_iff_minor (r := r) A (specialize p)).mpr ⟨rows,cols,hNZ'⟩
  have hHigh := rank_universal_generic_ge_field_extension K e p n d
  have hG := rank_add_planeDim n (universalGenericMarks K (ι := ι)) d
  have hP := rank_add_planeDim n p d
  change ((universalMatrix ℤ n d).map (specialize (universalGenericMarks K (ι := ι)))).rank ≤
    ((universalMatrix ℤ n d).map (specialize p)).rank at hLow
  omega

end EPIShared.ActualAtSitesMatrix
