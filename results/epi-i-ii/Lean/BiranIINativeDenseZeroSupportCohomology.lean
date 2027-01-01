import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Induction
import TauCeti.Topology.KrullDimension.ClosedCover

/-! Actual dimension dévissage for proper coherent cohomology.
The support is the closed subscheme cut out by the annihilator,
not a supplied hypothetical support. A dense-zero module is the
pushforward of its actual pullback from this lower-dimensional
closed subscheme, including nilpotents. -/
namespace BiranII.NativeDenseZeroSupportCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- The true scheme-theoretic support of a coherent module vanishing
on a dense open has strictly smaller dimension, and all actual
cohomology groups vanish precisely when the groups on that support
vanish. -/
theorem actual_native_dense_zero_coherent_support
    {X : Scheme.{u}} [IsNoetherian X] [Nonempty X]
    (M : X.Modules) [M.IsFinitePresentation]
    (U : X.Opens) (hU : Dense (U : Set X)) (hZero : IsZero (M.restrict U.ι))
    (hDim : topologicalKrullDim X ≠ ⊤) :
    ∃ (I : X.IdealSheafData) (L : I.subscheme.Modules),
      L.IsFinitePresentation ∧
      topologicalKrullDim I.subscheme < topologicalKrullDim X ∧
      Nonempty (M ≅ (Scheme.Modules.pushforward I.subschemeι).obj L) ∧
      (∀ q : ℕ,Subsingleton (Cohomology M q) ↔ Subsingleton (Cohomology L q)) := by
  let hM (V : X.affineOpens) : Module.Finite Γ(X,V) Γ(M,V) :=
    M.finite_sections_of_isAffineOpen V V.property
  let I := M.annihilator hM
  let i := I.subschemeι
  let L := (Scheme.Modules.pullback i).obj M
  let _ : L.IsFinitePresentation := inferInstance
  let _ : IsIso ((pullbackPushforwardAdjunction i).unit.app M) :=
    isIso_unit_app_of_ker_ideal_le_annihilator i M fun V => by
      change I.subschemeι.ker.ideal V ≤ _
      rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,M.annihilator_ideal hM V]
  let e : M ≅ (Scheme.Modules.pushforward i).obj L :=
    asIso ((pullbackPushforwardAdjunction i).unit.app M)
  have hDis : Disjoint (U : Set X) (Set.range i) := by
    change Disjoint (U : Set X) (Set.range I.subschemeι)
    rw [I.range_subschemeι]
    exact M.disjoint_support_annihilator_of_isZero_restrict hM U hZero
  have hRange (x : I.subscheme) : i x ∈ (U : Set X)ᶜ := by
    intro hx
    exact Set.disjoint_left.mp hDis hx ⟨x,rfl⟩
  have hLe : topologicalKrullDim I.subscheme ≤ topologicalKrullDim ↥((U : Set X)ᶜ) :=
    (i.isClosedEmbedding.isEmbedding.codRestrict _ hRange).isInducing.topologicalKrullDim_le
  have hLt := U.isOpen.topologicalKrullDim_compl_lt hU hDim
  refine ⟨I,L,inferInstance,hLe.trans_lt hLt,⟨e⟩,fun q => ?_⟩
  exact (subsingleton_cohomology_congr e q).trans
    (i.cohomologyPushforwardIsoOfIsAffineHom L q).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

/-- The exact kernel and cokernel of the actual coherent comparison
provide the two ordinary long exact cohomology sequences used for
dimension shifting. The degree on the cokernel really is q, not
q+1. -/
theorem actual_native_vanishing_of_kernel_cokernel_and_target
    {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) (q : ℕ)
    (hK : Subsingleton (Cohomology (kernel f) (q+1)))
    (hC : Subsingleton (Cohomology (cokernel f) q))
    (hN : Subsingleton (Cohomology N (q+1))) :
    Subsingleton (Cohomology M (q+1)) := by
  let S := ShortComplex.cokernelSequence (image.ι f)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.cokernelSequence_exact _)
    (inferInstanceAs (Mono (image.ι f)))
    (inferInstanceAs (Epi (cokernel.π (image.ι f))))
  have hC' : Subsingleton (Cohomology S.X₃ q) :=
    (subsingleton_cohomology_congr (cokernelImageι f).symm q).mp hC
  have hIm : Subsingleton (Cohomology (image f) (q+1)) :=
    subsingleton_cohomology_X₁ hS q (q+1) rfl hC' hN
  let T := ShortComplex.kernelSequence (factorThruImage f)
  have hT : T.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.kernelSequence_exact _)
    (inferInstanceAs (Mono (kernel.ι (factorThruImage f))))
    (inferInstanceAs (Epi (factorThruImage f)))
  have hK' : Subsingleton (Cohomology T.X₁ (q+1)) :=
    (subsingleton_cohomology_congr (kernelFactorThruImage f).symm (q+1)).mp hK
  exact subsingleton_cohomology_X₂ hT (q+1) hK' hIm

end
end BiranII.NativeDenseZeroSupportCohomology
