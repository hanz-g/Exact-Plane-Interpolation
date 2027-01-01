import EPIPaperICommonFibreWeightedJets
import EPIPaperICommonSpecializationImage
import EPIPaperICommonSymmetricEvaluationKernel

/-! I, §§6–7. Reduction of integral weighted sections and upper semicontinuity for line extensions on proper flat families. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V T : X.Modules}
    {m : ℕ} (g : Y ⟶ X)


section
/-! The comparison of the pulled-back twisted symmetric power with its intrinsic construction on a fibre acts linearly on the entire space of sections. -/
def fibreEquiv (L : Type u) [Field L] [Y.Over (Spec (.of L))]
    (V T : X.Modules) (m : ℕ) :
    Γ((pullback g).obj (symPow V m ⊗ T),⊤) ≃ₗ[L]
      Γ(symPow ((pullback g).obj V) m ⊗ (pullback g).obj T,⊤) :=
  LinearEquiv.ofBijective (linear L (twistedComparison g V T m).hom)
    ((sectionsFunctor (⊤ : Y.Opens)).mapIso (twistedComparison g V T m)).toLinearEquiv.bijective

theorem fibreEquiv_apply (L : Type u) [Field L] [Y.Over (Spec (.of L))]
    (s : Γ(symPow V m ⊗ T,⊤)) :
    fibreEquiv g L V T m (g.pullbackSections (symPow V m ⊗ T) ⊤ s) = fibreSection g s := rfl
end

section
/-! Specialize an arbitrary subspace while retaining the intrinsic twisted sections on both fibres. -/
open TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] [X.Over (Spec (.of (PowerSeries K)))]
    [Flat (X ↘ Spec (.of (PowerSeries K)))] [IsProper (X ↘ Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ X} [C.Over (Spec (.of K))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    (H₀ : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
include H H₀

set_option maxRecDepth 4000 in
theorem twisted_image (ft : isFiniteLocallyFree X (symPow V m ⊗ T))
    (P : Submodule L Γ(symPow ((pullback g).obj V) m ⊗ (pullback g).obj T,⊤)) :
    ∃ B : Submodule K Γ(symPow ((pullback i).obj V) m ⊗ (pullback i).obj T,⊤),
      (∀ y, y ∈ B ↔ ∃ s : Γ(symPow V m ⊗ T,⊤), fibreSection g s ∈ P ∧ fibreSection i s = y) ∧
      Module.Finite L P ∧ Module.finrank L P ≤ Module.finrank K B := by
  let A := symPow V m ⊗ T
  have : A.IsFinitePresentation := ft.2
  let u := fibreEquiv g L V T m
  let v := fibreEquiv i K V T m
  let Q := P.comap u.toLinearMap
  obtain ⟨D,hD,fD,rD⟩ := EPI.FastChain.Specialization.image A ft H₀ H Q
  let e : Q ≃ₗ[L] P := u.ofSubmodule' P
  let B := D.map v.toLinearMap
  let f : D ≃ₗ[K] B := v.submoduleMap D
  refine ⟨B,?_,Module.Finite.equiv e,?_⟩
  · intro y
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨s,h₁,rfl⟩ := (hD z).mp hz
      exact ⟨s,h₁,rfl⟩
    rintro ⟨s,hs,rfl⟩
    exact ⟨_,(hD _).mpr ⟨s,hs,rfl⟩,rfl⟩
  rw [← e.finrank_eq,← f.finrank_eq]
  exact rD
end

section
/-! Intrinsic weighted systems on arbitrary fibres and finiteness on proper fibres. -/
open TauCeti.AlgebraicGeometry
variable {D W : X.Modules} {j : D ⟶ V} {q : V ⟶ W}
  {I : X.IdealSheafData} {w : ℕ → ℕ} [V.IsQuasicoherent]

def fibreWeighted (L : Type u) [Field L] [Y.Over (Spec (.of L))]
    (j : D ⟶ V) (q : V ⟶ W) (I : X.IdealSheafData)
    (w : ℕ → ℕ) (m : ℕ) (T : X.Modules) :
    Submodule L Γ(symPow ((pullback g).obj V) m ⊗ (pullback g).obj T,⊤) :=
  actualSaturatedWeightedSections (K:=L) ((pullback g).map j) ((pullback g).map q)
    (I.comap g) w m ((pullback g).obj T)

theorem fibreWeighted_finite (L : Type u) [Field L] [Y.Over (Spec (.of L))]
    [IsProper (Y ↘ Spec (.of L))] (j : D ⟶ V) (q : V ⟶ W)
    (I : X.IdealSheafData) (w : ℕ → ℕ) (ft : isFiniteLocallyFree X (symPow V m ⊗ T)) :
    Module.Finite L (fibreWeighted g L j q I w m T) := by
  let A := symPow V m ⊗ T
  have : A.IsLocallyFree := ft.1
  have : A.IsFinitePresentation := ft.2
  have d : isFiniteLocallyFree Y ((pullback g).obj A) :=
    ⟨isLocallyFree_pullback g A,isFinitePresentation_pullback g A⟩
  have := finite_bundle_sections L d
  have := Module.Finite.equiv (fibreEquiv g L V T m)
  infer_instance
end

section
/-! The special image of precisely the integral weighted sections controls the full generic weighted dimension. The other special sections are irrelevant. -/
open TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] [X.Over (Spec (.of (PowerSeries K)))]
    [Flat (X ↘ Spec (.of (PowerSeries K)))] [IsProper (X ↘ Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ X} [C.Over (Spec (.of K))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    (H₀ : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
include H H₀
variable {D W : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ W.obj} {z : j ≫ q = 0}
    [V.IsQuasicoherent] (σ : Spec (.of (PowerSeries K)) ⟶ X)
    (sσ : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _)
    (cart : σ.ker.IsEffectiveCartier) (a : (ShortComplex.mk j q z).ShortExact)
    {w : ℕ → ℕ} (d : Monotone w)
include sσ cart a d

set_option maxRecDepth 4000 in
theorem weighted_limit (N : InvertibleSheaf X) (m : ℕ) :
    ∃ B : Submodule K Γ(symPow ((pullback i).obj V) m ⊗ (pullback i).obj N.obj,⊤),
      (∀ y, y ∈ B ↔ ∃ s : Γ(symPow V m ⊗ N.obj,⊤),
        Allowed j q σ.ker w s ∧ fibreSection i s = y) ∧
      B ≤ fibreWeighted i K j q σ.ker w m N.obj ∧
      Module.Finite L (fibreWeighted g L j q σ.ker w m N.obj) ∧
      Module.finrank L (fibreWeighted g L j q σ.ker w m N.obj) ≤ Module.finrank K B := by
  have ft := twist_vector_bundle (B:=D) (N:=W) a N m
  obtain ⟨B,hB,fB,rB⟩ := twisted_image g H H₀ ft (fibreWeighted g L j q σ.ker w m N.obj)
  obtain ⟨U,h,k,⟨t,ht⟩,⟨l⟩,e,b,u⟩ := cartier_chart (T:=N.obj) σ a cart
  have test (s : Γ(symPow V m ⊗ N.obj,⊤)) :
      fibreSection g s ∈ fibreWeighted g L j q σ.ker w m N.obj ↔ Allowed j q σ.ker w s :=
    allowed_generic_iff g H σ sσ k h cart ht u l d s
  refine ⟨B,?_,?_,fB,rB⟩
  · intro y
    simp only [hB,test]
  intro y hy
  obtain ⟨s,hs,rfl⟩ := (hB y).mp hy
  have : IsAffineHom i := MorphismProperty.of_isPullback H₀.flip inferInstance
  exact specialize_weighted g σ sσ H i a cart d hs
end

section
/-! Upper semicontinuity of the twisted binary weighted systems on the actual generic and closed fibres of a proper flat trait. -/
open TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] [X.Over (Spec (.of (PowerSeries K)))]
    [Flat (X ↘ Spec (.of (PowerSeries K)))] [IsProper (X ↘ Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ X} [C.Over (Spec (.of K))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    (H₀ : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
include H H₀
variable {D W : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ W.obj} {z : j ≫ q = 0}
    [V.IsQuasicoherent] (σ : Spec (.of (PowerSeries K)) ⟶ X)
    (sσ : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _)
    (cart : σ.ker.IsEffectiveCartier) (a : (ShortComplex.mk j q z).ShortExact)
    {w : ℕ → ℕ} (d : Monotone w)
include sσ cart a d

set_option maxRecDepth 4000 in
theorem weighted_upper (N : InvertibleSheaf X) (m : ℕ) :
    Module.Finite L (fibreWeighted g L j q σ.ker w m N.obj) ∧
    Module.Finite K (fibreWeighted i K j q σ.ker w m N.obj) ∧
    Module.finrank L (fibreWeighted g L j q σ.ker w m N.obj) ≤
      Module.finrank K (fibreWeighted i K j q σ.ker w m N.obj) := by
  have : IsProper (C ↘ Spec (.of K)) := MorphismProperty.of_isPullback H₀ inferInstance
  have ft := twist_vector_bundle (B:=D) (N:=W) a N m
  have f := fibreWeighted_finite i K j q σ.ker w ft
  obtain ⟨B,_,inc,hb,r⟩ := weighted_limit g H H₀ σ sσ cart a d N m
  exact ⟨hb,f,r.trans (Submodule.finrank_mono inc)⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
