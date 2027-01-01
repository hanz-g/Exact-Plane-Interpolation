import BiranIINativeDenseZeroSupportCohomology
import BiranIINativeProperDenseAcyclicApproximation
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Kernels
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian

/-! Proper coherent Grothendieck vanishing over a field without
projectivity: actual Chow approximation, actual lower-dimensional
annihilator subschemes, and actual long exact cohomology sequences.
The dimension induction controls all degrees at least the cutoff;
the cokernel at degree q-1 really uses the smaller support
dimension. -/
namespace BiranII.NativeProperCoherentDimensionVanishing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeDenseZeroSupportCohomology
open BiranII.NativeProperDenseAcyclicApproximation
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- Induct uniformly in the vanishing cutoff, over all actual proper
schemes and their coherent modules. No irreducibility, reducedness,
smoothness, projectivity, or affine-cover cardinality is assumed. -/
theorem actual_native_proper_coherent_vanishing_by_dimension_bound
    (k : Type u) [Field k] (d : ℕ) :
    ∀ {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
      [IsProper (X ↘ Spec (CommRingCat.of k))]
      (M : X.Modules) [M.IsFinitePresentation] (q : ℕ),
      topologicalKrullDim X < d → d ≤ q → Subsingleton (Cohomology M q) := by
  induction d with
  | zero =>
    intro X ov hp M hM q hDim _
    have : IsEmpty X := ⟨fun x => by
      have : Nonempty (TopologicalSpace.IrreducibleCloseds X) :=
        ⟨⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩⟩
      have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim X := Order.krullDim_nonneg
      have h := h0.trans_lt hDim
      simp at h⟩
    exact subsingleton_cohomology_of_isEmpty M q
  | succ d ih =>
    intro X ov hp M hM q hDim hq
    rcases isEmpty_or_nonempty X with hEmpty | hNonempty
    · exact subsingleton_cohomology_of_isEmpty M q
    let _ : Nonempty X := hNonempty
    let _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (CommRingCat.of k))
    have hTop : topologicalKrullDim X ≠ ⊤ := ne_top_of_lt hDim
    have hBound : topologicalKrullDim X ≤ d :=
      ENat.WithBot.lt_add_one_iff.mp (by simpa using hDim)
    obtain ⟨r,rfl⟩ : ∃ r : ℕ,q=r+1 := ⟨q-1,by omega⟩
    have hr : d ≤ r := by omega
    obtain ⟨N,hN,f,U,hU,hIso,hVan⟩ :=
      actual_native_proper_dense_acyclic_approximation (k := k) (X := X) M
    let _ : N.IsFinitePresentation := hN
    let _ : IsIso ((restrictFunctor U.ι).map f) := hIso
    have hSupport (P : X.Modules) [P.IsFinitePresentation]
        (hP : IsZero (P.restrict U.ι)) (n : ℕ) (hn : d ≤ n) :
        Subsingleton (Cohomology P n) := by
      obtain ⟨I,L,hL,hLt,_,hCoh⟩ :=
        actual_native_dense_zero_coherent_support P U hU hP hTop
      let _ : I.subscheme.Over (Spec (CommRingCat.of k)) :=
        ⟨I.subschemeι ≫ X ↘ Spec (CommRingCat.of k)⟩
      let _ : IsProper (I.subscheme ↘ Spec (CommRingCat.of k)) :=
        inferInstanceAs (IsProper (I.subschemeι ≫ X ↘ Spec (CommRingCat.of k)))
      let _ : L.IsFinitePresentation := hL
      exact (hCoh n).mpr (ih (X := I.subscheme) L n (hLt.trans_le hBound) hn)
    have hKer : IsZero ((kernel f).restrict U.ι) :=
      (restrictFunctor U.ι).isZero_obj_kernel_of_mono_map f
    have hCoker : IsZero ((cokernel f).restrict U.ι) :=
      (restrictFunctor U.ι).isZero_obj_cokernel_of_epi_map f
    exact actual_native_vanishing_of_kernel_cokernel_and_target f r
      (hSupport (kernel f) hKer (r+1) (hr.trans (Nat.le_succ r)))
      (hSupport (cokernel f) hCoker r hr)
      (hVan (r+1) (hDim.trans_le (by exact_mod_cast hq)))

/-- Grothendieck vanishing for actual coherent modules on proper
schemes over a field, with the printed dimension bound. -/
theorem actual_native_proper_coherent_dimension_vanishing
    {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [IsProper (X ↘ Spec (CommRingCat.of k))]
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ)
    (hq : topologicalKrullDim X < q) :
    Subsingleton (Cohomology M q) :=
  actual_native_proper_coherent_vanishing_by_dimension_bound k q M q hq le_rfl

end
end BiranII.NativeProperCoherentDimensionVanishing
