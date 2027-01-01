import BiranIINativeAffineMarkParameterRing
import BiranIIUniversalEtaleTaylorSpecialization
import EPI.PolynomialJet

/-! A finite matrix of the genuine relative Taylor coefficients of
a labelled tuple of original chart functions. The columns are supplied
by actual section-frame readbacks in the intended surface application;
the matrix entries themselves are now regular functions on the exact
affine parameter ring of that ordered roster. -/
namespace BiranII.NativeUniversalTaylorJetMatrix
open UniversalEtaleTaylorRing UniversalEtaleTaylor UniversalEtaleTaylorSpecialization
open NativeAffineMarkParameterRing
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {ι J : Type u}

abbrev JetRow (w : ι → ℕ) := Σ i : ι, Σ t : Fin (w i), Fin (t.val + 1)

def rowExponent {w : ι → ℕ} (b : JetRow w) : Fin 2 →₀ ℕ :=
  EPI.PolynomialJet.index b.2.2.val b.2.2.rev.val

theorem rowExponent_lt {w : ι → ℕ} (b : JetRow w) :
    (rowExponent b).degree < w b.1 := by
  rw [rowExponent,EPI.PolynomialJet.index_degree]
  have ht := b.2.1.isLt
  have hj := b.2.2.isLt
  rw [Fin.val_rev]
  omega

theorem rowWeight_ne_zero {w : ι → ℕ} (b : JetRow w) :
    w b.1 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt b.2.1.isLt)

def universalTaylorJetMatrix (A : ι → CommAlgCat.{u} k)
    (φ : ∀ i, MvPolynomial (Fin 2) k →+* A i) (hφ : ∀ i, (φ i).Etale)
    (w : ι → ℕ) (f : ∀ i, J → A i) : Matrix (JetRow w) J (parameterRing A) :=
  Matrix.of fun b j => parameterInclusion A b.1
    (truncatedCoeff (A b.1) (w b.1) (rowExponent b) (rowExponent_lt b)
      (universalEtaleTaylor (φ b.1) (hφ b.1) (w b.1) (rowWeight_ne_zero b) (f b.1 j)))

theorem universalTaylorJetMatrix_specialized_entry
    (A : ι → CommAlgCat.{u} k)
    (φ : ∀ i, MvPolynomial (Fin 2) k →+* A i) (hφ : ∀ i, (φ i).Etale)
    (w : ι → ℕ) (f : ∀ i, J → A i)
    {F : Type u} [Field F] [Algebra k F] (q : ∀ i, A i →ₐ[k] F)
    (b : JetRow w) (j : J)
    (S : A b.1 →+* Truncated F (w b.1))
    (hS : (augmentation F (w b.1) (rowWeight_ne_zero b)).comp S =
      (q b.1).toRingHom)
    (hShift : S.comp (φ b.1) =
      (truncatedMap (q b.1).toRingHom (w b.1)).comp (shiftedCoordinateMap (φ b.1) (w b.1))) :
    ((universalTaylorJetMatrix A φ hφ w f).map (parameterPoint A q).toRingHom) b j =
      truncatedCoeff F (w b.1) (rowExponent b) (rowExponent_lt b) (S (f b.1 j)) := by
  change parameterPoint A q (parameterInclusion A b.1
    (truncatedCoeff (A b.1) (w b.1) (rowExponent b) (rowExponent_lt b)
      (universalEtaleTaylor (φ b.1) (hφ b.1) (w b.1) (rowWeight_ne_zero b) (f b.1 j)))) = _
  rw [parameterPoint_inclusion]
  exact (actual_marked_taylor_coefficient (φ b.1) (hφ b.1) (q b.1).toRingHom
     (w b.1) (rowWeight_ne_zero b) S hS hShift (rowExponent b) (rowExponent_lt b) (f b.1 j)).symm

theorem actual_witness_universalTaylorJetMatrix_minor [Finite ι] [Finite J]
    (A : ι → CommAlgCat.{u} k)
    (φ : ∀ i, MvPolynomial (Fin 2) k →+* A i) (hφ : ∀ i, (φ i).Etale)
    (w : ι → ℕ) (f : ∀ i, J → A i)
    {F : Type u} [Field F] [Algebra k F] (q : ∀ i, A i →ₐ[k] F) (r : ℕ)
    (hr : r ≤ ((universalTaylorJetMatrix A φ hφ w f).map (parameterPoint A q).toRingHom).rank) :
    ∃ δ : parameterRing A, parameterPoint A q δ ≠ 0 ∧
      ∀ (L : Type u) [Field L] [Algebra k L] (p : ∀ i, A i →ₐ[k] L),
        parameterPoint A p δ ≠ 0 →
        r ≤ ((universalTaylorJetMatrix A φ hφ w f).map (parameterPoint A p).toRingHom).rank := by
  let M := universalTaylorJetMatrix A φ hφ w f
  obtain ⟨rows,cols,hδ⟩ := (EPIShared.MarkedRankOpen.le_rank_iff_minor M
    (parameterPoint A q).toRingHom).mp hr
  refine ⟨(M.submatrix rows cols).det,hδ,?_⟩
  intro L _ _ p hp
  exact EPIShared.MarkedRankOpen.rank_ge_of_mapped_minor_ne_zero
    M rows cols (parameterPoint A p).toRingHom hp
end
end BiranII.NativeUniversalTaylorJetMatrix
