import BiranIIActualOriginalCollisionAllDegree
import BiranIIActualNativeCollisionParameterOpen
import BiranIINativeActualInvertibleCofinalFrames
import BiranIIJointFramedRoster
import BiranIINativeOriginalMarkChartDomain

/-! Original II Prop. 5.1. Choose one genuine framed étale chart at the
given original point of the smooth integral surface and retain the
arbitrary finite-dimensional subspace of the original invertible
module. The all-degree bound holds on a dense open of the original
ordered configuration scheme, including its distinct locus, and is
read on the actual native marked evaluation maps. -/
namespace BiranII.NativeOriginalCollisionAllDegree
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules Module LinearMap EPI.ActualOpenDualFrame
open NativeOriginalCollisionAffineCoefficient NativeOriginalCollisionParameterOpen
open NativeActualInvertibleCofinalFrames NativeOriginalMarkChartDomain
open NativeOrderedSchemePower NativeOrderedDistinctConfiguration
open OriginalSurfaceAffineLabel BiranII.JointGluing
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_proposition_five_one
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Uncountable k]
    {Y : Scheme.{u}} [IsIntegral Y] [Y.Over (Spec (CommRingCat.of k))]
    [SmoothOfRelativeDimension 2 (Y ↘ Spec (CommRingCat.of k))]
    [IsProper (Y ↘ Spec (CommRingCat.of k))]
    (M : Y.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M)
    (m : Spec (CommRingCat.of k) ⟶ Y)
    (hm : m ≫ (Y ↘ Spec (CommRingCat.of k)) = 𝟙 (Spec (CommRingCat.of k)))
    (V : Submodule k Γ(M,⊤)) [FiniteDimensional k V]
    {I : Type u} [Fintype I] (n : I → ℕ) (p : I → k × k) (hp : Function.Injective p) :
    let π := Y ↘ Spec (CommRingCat.of k)
    let h := actualCollisionOuterGradedSize k M V m
    let c := actualCollisionInnerGradedSize n p
    let N := Fintype.card I
    ∃ s : ℕ, (∀ j ≥ s, h j = 0 ∧ c j = 0) ∧
      (∑ j ∈ Finset.range s,h j) = finrank k V ∧
      (∑ j ∈ Finset.range s,c j) = jetLength n ∧
      ∃ G : (orderedPower π N).Opens,
        Dense (G : Set (orderedPower π N)) ∧
        Dense ((orderedDistinctOpen π N).ι ⁻¹' (G : Set (orderedPower π N))) ∧
        ∀ (t : Spec (CommRingCat.of k) ⟶ orderedPower π N)
          (_ht : t ≫ orderedGround π N = 𝟙 (Spec (CommRingCat.of k)))
          (x : Spec (CommRingCat.of k)), t x ∈ G →
          actualCollisionMarkedTupleBounds M V
            (fun i => t ≫ orderedProjection π N (Fintype.equivFin I i)) n h c s := by
  classical
  intro π h c N
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 _
  let _ : IsSeparated π := inferInstance
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : IsClosedImmersion m := isClosedImmersion_of_comp_eq_id π m hm
  have hFrames := actual_native_genuine_invertible_hasCofinalFrames M hM
  let marks : Unit → (Spec (CommRingCat.of k) ⟶ Y) := fun _ => m
  have hBase (i : Unit) : marks i ≫ π = 𝟙 (Spec (CommRingCat.of k)) := hm
  have hDistinct : Function.Injective (fun i : Unit => marks i (⊥ : PrimeSpectrum k)) :=
    fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨A,alg,v,hv,hOpen,owns,coord,_avoid,hEt,_hKer,⟨ef⟩⟩ :=
    framed_charts π marks hBase M hFrames hDistinct
  let _ : Algebra k (A ()) := alg ()
  let _ : IsOpenImmersion (v ()) := hOpen ()
  let B : CommAlgCat.{u} k := CommAlgCat.of k (A ())
  let q : A () →ₐ[k] k := originalSurfaceAffinePointCoeff
    (v := v ()) (p := m) (π := π) (hp := owns ()) (hv := hv ()) (hpk := hm)
  have hq : Spec.map (CommRingCat.ofHom q.toRingHom) ≫ v () = m :=
    original_surface_affine_point_reads_label
      (v := v ()) (p := m) (π := π) (hp := owns ()) (hv := hv ()) (hpk := hm)
  obtain ⟨e⟩ := actual_native_open_range_frame_to_affine_chart (v ()) M (ef ())
  have hDom := actual_original_mark_chart_domain_finiteType π B (v ()) (hv ()) q
  let _ : IsDomain (A ()) := hDom.2.1
  let _ : Algebra.FiniteType k (A ()) := hDom.2.2
  have hEt' : (coord ()).toRingHom.Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp (hEt ())
  obtain ⟨s,hTail,hTot,cTot,hTest⟩ :=
    actual_original_collision_all_degree_on_chart (v ()) (hv ()) M hFrames e (coord ()) hEt' m q hq V n p hp
  obtain ⟨G,hDense,hDenseDistinct,hRead⟩ :=
    actual_native_collision_principal_on_original_roster π (v ()) (hv ()) _ hTest
  refine ⟨s,hTail,hTot,cTot,G,hDense,hDenseDistinct,?_⟩
  intro t ht x hx
  have hAlg : CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact Algebra.algebraMap_self_apply
  have hSelf : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (CommRingCat.of k)) := by
    rw [hAlg,Spec.map_id]
  obtain ⟨q',hQ,hProj⟩ := hRead t (ht.trans hSelf.symm) x hx
  have hMarks : (fun i : I => t ≫ orderedProjection π N (Fintype.equivFin I i)) =
      (fun i : I => Spec.map (CommRingCat.ofHom (q' i).toRingHom) ≫ v ()) := funext hProj
  rw [hMarks]
  exact hQ.2

end
end BiranII.NativeOriginalCollisionAllDegree
