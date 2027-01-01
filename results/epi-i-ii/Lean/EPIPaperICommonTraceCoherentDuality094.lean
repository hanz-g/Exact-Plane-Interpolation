import EPIPaperICommonTraceCupPairing094
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample

/-! I 2.6. Top duality on all coherent sheaves by descent from negative twists. -/

namespace EPI.Incidence.SurfaceTrace
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open MonoidalCategory CategoryTheory.Limits

section
/-! Paper I, Proposition 2.6. A presentation by line bundles and right exactness of top cohomology. -/
variable [X.IsProjectiveOver K] (d : topologicalKrullDim X ≤ 2)
  {F G : X.Modules} [F.IsQuasicoherent] [F.IsFiniteType] [G.IsQuasicoherent]
  (f : F ⟶ G) [Epi f]
include K d

omit [F.IsFiniteType] in
/-- Top cohomology carries an epimorphism of coherent sheaves to
a surjection. No dimension bound on the support of the kernel is needed. -/
theorem top_epi : topOnto f := by
  have : AlgebraicGeometry.IsNoetherian X :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have h : (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_kernel f }
  have z := Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt K
    (kernel f) (q:=3) (lt_of_le_of_lt d (by norm_num))
  intro x
  exact (exact_cohomologyMap_cohomologyδ h 2 3 rfl x).mp (z.elim _ _)

omit K d [Field K] [X.Over (Spec (.of K))] [X.IsProjectiveOver K] in
theorem epi_sum [AlgebraicGeometry.IsNoetherian X] (H : InvertibleSheaf X) (a : (mk H).IsAmple) :
    ∃ L : InvertibleSheaf X, ∃ k : ℕ, ∃ p : (⨁ fun _ : Fin k => L.obj) ⟶ F, Epi p := by
  obtain ⟨n,h⟩ := F.exists_epi_biproduct_of_isAmple H a
  obtain ⟨L,e⟩ := mk_surjective ((mk H ^ n)⁻¹)
  exact ⟨L,h n le_rfl L e⟩
end

section
/-! Paper I, Proposition 2.6. Detection by a coherent presentation. -/
variable [X.IsProjectiveOver K] [IsIntegral X] (d : topologicalKrullDim X ≤ 2)
  {W : InvertibleSheaf X} {t : Module.Dual K (Cohomology W.obj 2)} (ht : t ≠ 0)
  (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
include d ht

/-- A coherent sheaf admits an epimorphism from a finite sum of
lines, so one can test a map to the canonical sheaf on lines. -/
theorem injective_pair : Function.Injective (pairing t F) := by
  have : AlgebraicGeometry.IsNoetherian X :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))
  obtain ⟨H,a⟩ := Scheme.IsProjectiveOver.exists_isAmple K X
  obtain ⟨L,n,p,hp⟩ := epi_sum (F:=F) H a
  intro f g e
  apply (cancel_epi p).mp
  apply biproduct.hom_ext'
  intro j
  rw [← Category.assoc,← Category.assoc]
  apply injective_lines d ht L
  rw [pre_pair,pre_pair,e]

omit d ht [X.IsProjectiveOver K] [IsIntegral X] [F.IsFiniteType] [F.IsQuasicoherent] in
theorem test_sum {n : ℕ} (B : Fin n → X.Modules)
    {u v : Module.Dual K (Cohomology (⨁ B) 2)}
    (h : ∀ j, u.comp (cohomologyMapBaseLinear K X (biproduct.ι B j) 2) =
       v.comp (cohomologyMapBaseLinear K X (biproduct.ι B j) 2)) : u = v := by
  ext x
  obtain ⟨y,rfl⟩ := (cohomologyBiproductLinearEquiv K B 2).symm.surjective x
  rw [cohomologyBiproductLinearEquiv_symm_apply,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun j _ => LinearMap.congr_fun (h j) (y j))
end

section
/-! Paper I, Proposition 2.6. Represent functionals on a finite sum and descend to a quotient. -/
variable {W : InvertibleSheaf X} {t : Module.Dual K (Cohomology W.obj 2)}

theorem represent_sum (L : InvertibleSheaf X) (h : Function.Surjective (pairing t L.obj))
    (n : ℕ) : Function.Surjective (pairing t (⨁ fun _ : Fin n => L.obj)) := by
  let B := fun _ : Fin n => L.obj
  intro a
  choose f r using fun j => h (a.comp (cohomologyMapBaseLinear K X (biproduct.ι B j) 2))
  refine ⟨biproduct.desc f, test_sum B ?_⟩
  intro j
  rw [← pre_pair,biproduct.ι_desc]
  exact r j

variable [X.IsProjectiveOver K] [IsIntegral X] (d : topologicalKrullDim X ≤ 2)
  (ht : t ≠ 0) {F G : X.Modules}
  [F.IsQuasicoherent] [F.IsFiniteType] [G.IsQuasicoherent]
  (p : F ⟶ G) [Epi p]
include d ht p

/-- Lift a functional to the source of a presentation. The representing
morphism is zero on the kernel by injectivity there, hence descends. -/
theorem represent_quotient (h : Function.Surjective (pairing t F)) :
    Function.Surjective (pairing t G) := by
  have : AlgebraicGeometry.IsNoetherian X :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))
  intro a
  obtain ⟨f,e⟩ := h (a.comp (cohomologyMapBaseLinear K X p 2))
  have z : kernel.ι p ≫ f = 0 := by
    apply injective_pair d ht (kernel p)
    rw [pre_pair,e,LinearMap.comp_assoc,← cohomologyMapBaseLinear_comp,kernel.condition,
      cohomologyMapBaseLinear_zero,LinearMap.comp_zero,map_zero]
  obtain ⟨g,hg⟩ := (ShortComplex.exact_kernel p).desc' f z
  refine ⟨g,?_⟩
  change p ≫ g = f at hg
  rw [← hg,pre_pair] at e
  ext x
  obtain ⟨y,rfl⟩ := top_epi (K:=K) d p x
  exact LinearMap.congr_fun e y
end

section
/-! Paper I, Proposition 2.6. Top-degree duality for arbitrary coherent sheaves. -/
open Filter
variable [X.IsProjectiveOver K] [IsIntegral X] [IsAlgClosed K]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {ι : Type*} [Fintype ι] (P : PlaneData K ι X)
  (b : betti K (1 : LineBundleClass X) 1 = 0)
  {W : InvertibleSheaf X} (h : mk W = canonicalClass P)
  {t : Module.Dual K (Cohomology W.obj 2)} (ht : t ≠ 0)
include d b h ht

/-- The top-degree duality map for every coherent sheaf.
No vanishing assumption is made on that sheaf. -/
theorem trace_duality (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    Function.Bijective (pairing t F) := by
  refine ⟨injective_pair d.le ht F,?_⟩
  have : AlgebraicGeometry.IsNoetherian X :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))
  obtain ⟨H,a⟩ := Scheme.IsProjectiveOver.exists_isAmple K X
  obtain ⟨N,r⟩ := F.exists_epi_biproduct_of_isAmple H a
  obtain ⟨n,q,l⟩ := ((eventual_rank a d P b).and (eventually_ge_atTop N)).exists
  obtain ⟨L,e⟩ := mk_surjective ((mk H ^ n)⁻¹)
  obtain ⟨k,p,hp⟩ := r n l L e
  have m : betti K (mk L) 2 = betti K (mk W * (mk L)⁻¹) 0 := by
    rw [h,e,inv_inv,q]
  exact represent_quotient d.le ht p (represent_sum L (bijective_lines d.le ht L m).2 k)
end

end
end EPI.Incidence.SurfaceTrace
