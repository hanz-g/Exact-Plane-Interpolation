import BiranIIJointGeometricMinimum

/-! Paper II, Corollary 4.7, the finite comparison before any asymptotic or nef argument. On the
exact fixed marked restriction maps of Theorem 3.1, the difference of restrictions takes its
values in the actual binary trace spaces. No genericity of the chosen attaching isomorphisms is
required. The same projectedMinimum constructed from fixedOuterMinimum supplies the minimizing
tuple. -/
namespace BiranII.JointGluing
open BiranII Module LinearMap
open BiranII.NativeTopJetTraceMotion
open BiranII.NativeRetainedProjectiveTwistAction
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v w

variable {k : Type u} [Field k]
variable {ι : Type v} [Fintype ι] {J : ι → Type w}
variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The first finite estimate in the proof of Corollary 4.7 on the
same fixed marked upper jet kernels and the same old restriction map. -/
theorem actual_fixed_marked_seam_total_bound
    (d : ι → ℕ) (n : ∀ i, J i → ℕ) (p : ∀ i, J i → k × k)
    (rFixed : ∀ i, V →ₗ[k] Layer k (d i))
    (a : ∀ i, Layer k (d i) ≃ₗ[k] Layer k (d i)) :
    let T := Module.finrank k V + ∑ i, Module.finrank k (ker (atSites (n i) (p i) (d i+1)))
    let C := ∑ i, (d i+1)
    let M := fixedSeamDimension d n p rFixed a
    0 ≤ (T : ℤ) - (M : ℤ) ∧ (T : ℤ) - (M : ℤ) ≤ (C : ℤ) := by
  intro T C M
  let f : (V × (∀ i, ↥(ker (atSites (n i) (p i) (d i+1))))) →ₗ[k]
      (∀ i, Layer k (d i)) :=
    (LinearMap.pi (fun i => (a i).toLinearMap.comp (rFixed i))).coprod
      (-(piMap (fun i => topJetTrace (n i) (p i) (d i))))
  have hSrc : Module.finrank k (V × (∀ i, ↥(ker (atSites (n i) (p i) (d i+1))))) = T := by
    rw [finrank_prod,finrank_pi_fintype]
  have hTarget : Module.finrank k (∀ i, Layer k (d i)) = C := by
    rw [finrank_pi_fintype]
    apply Finset.sum_congr rfl
    intro i _
    simp [Layer]
  have hTotal : Module.finrank k (range f) + M =
      Module.finrank k (V × (∀ i, ↥(ker (atSites (n i) (p i) (d i+1))))) :=
    f.finrank_range_add_finrank_ker
  rw [hSrc] at hTotal
  have hRange : Module.finrank k (range f) ≤ C := by
    rw [← hTarget]
    exact (range f).finrank_le
  omega

variable [CharZero k] [IsAlgClosed k] [DecidableEq ι]

/-- The second finite estimate, consuming the actual projectedMinimum
from the fixed native old attaching layer map. Its minimizing projective
tuple supplies the comparison with bnd, without imposing genericity on
the arbitrary attaching isomorphisms a in this conclusion. -/
theorem actual_projected_minimum_all_seam_difference
    (F : ∀ i, Finset (J i)) (n : ∀ i, J i → ℕ)
    (P₀ : ∀ i, J i → k × k) (d : ι → ℕ)
    (rFixed : ∀ i, V →ₗ[k] Layer k (d i)) (bnd : ℤ)
    (hMin : projectedMinimum F n P₀ d rFixed bnd) :
    let NN (i : ι) (a : F i) := n i a.val
    let PP (i : ι) (a : F i) := P₀ i a.val
    let T := Module.finrank k V + ∑ i, Module.finrank k (ker (atSites (NN i) (PP i) (d i+1)))
    let C := ∑ i, (d i+1)
    ∀ a : ∀ i, Layer k (d i) ≃ₗ[k] Layer k (d i),
      let M := fixedSeamDimension d NN PP rFixed a
      (0 ≤ (T : ℤ) - (M : ℤ) ∧ (T : ℤ) - (M : ℤ) ≤ (C : ℤ)) ∧
      (0 ≤ (M : ℤ) - bnd ∧ (M : ℤ) - bnd ≤ (C : ℤ)) := by
  classical
  intro NN PP T C
  let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  unfold projectedMinimum at hMin
  obtain ⟨x₀,Δ,hx₀,_hDense,_hAll,hLower,hGood⟩ := hMin
  have hAt := hGood x₀ hx₀
  obtain ⟨g,_hg,_hGround,_hTwist,hgEq⟩ := hAt.2.2
  let a₀ : ∀ i, Layer k (d i) ≃ₗ[k] Layer k (d i) :=
    fun i => actualRetainedProjectiveBinaryAction k (g i) (d i)
  have hm₀ : (fixedSeamDimension d NN PP rFixed a₀ : ℤ) = bnd :=
    (congrArg (fun z : ℕ => (z : ℤ)) hgEq).trans hAt.2.1
  have hTot₀ : 0 ≤ (T : ℤ) - (fixedSeamDimension d NN PP rFixed a₀ : ℤ) ∧
      (T : ℤ) - (fixedSeamDimension d NN PP rFixed a₀ : ℤ) ≤ (C : ℤ) :=
    actual_fixed_marked_seam_total_bound d NN PP rFixed a₀
  intro a M
  have hNow : 0 ≤ (T : ℤ) - (M : ℤ) ∧ (T : ℤ) - (M : ℤ) ≤ (C : ℤ) :=
    actual_fixed_marked_seam_total_bound d NN PP rFixed a
  have hLow : bnd ≤ (M : ℤ) := hLower a
  refine ⟨hNow,?_⟩
  omega

end
end BiranII.JointGluing
