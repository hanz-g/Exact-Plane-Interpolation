import EPIPaperICommonSpecializationCohomology
import EPIPaperICommonSpecializationImage

/-! I, §7.5. Restriction exactness for a principal fibre of a parameter-regular coherent sheaf and lifting on a proper curve family. The sheaf need not be a vector bundle at the nodes. -/

namespace EPI.FastChain.Specialization
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct
open TauCeti.AlgebraicGeometry
open BiranII.NativeClosedLineDiagram
universe u

section
/-! The parameter need only be regular on the module. No local freeness on the coarse family is used. -/
open BiranII.NativeBasisShortExact EPI.ActualPrincipalSpecialization
variable {X C : Scheme.{u}} (V : X.Modules) [V.IsQuasicoherent] (τ : Γ(X,⊤))
    [Mono (V.globalSectionsSmul τ)]

theorem principal_sequence (I : X.IdealSheafData)
    (hI : ∀ U : X.affineOpens, I.ideal U = Ideal.span {(X.presheaf.map U.val.leTop.op τ)}) :
    ∃ h : V.globalSectionsSmul τ ≫ nativePushPullLineUnit I.subschemeι V = 0,
      (ShortComplex.mk _ _ h).ShortExact := by
  let D : X.affineOpens → X.Opens := Subtype.val
  have hD : TopologicalSpace.Opens.IsBasis (Set.range D) := by
    rw [show Set.range D = X.affineOpens from Subtype.range_coe]
    exact X.isBasis_affineOpens
  have he := fun U => affine I V τ U (hI U)
  have hz := actual_native_basis_comp_zero (V.globalSectionsSmul τ)
    (nativePushPullLineUnit I.subschemeι V) D hD (fun U => (he U).2)
  refine ⟨hz,actual_native_basis_shortExact _ D hD ?_ (fun U => (he U).2)
    (fun U => (he U).1)⟩
  intro U
  exact (ModuleCat.mono_iff_injective _).mp
    ((sectionsFunctor U.val).map_mono (V.globalSectionsSmul τ))

theorem regular_sequence (i : C ⟶ X) [IsClosedImmersion i]
    (hI : ∀ U : X.affineOpens, i.ker.ideal U = Ideal.span {(X.presheaf.map U.val.leTop.op τ)}) :
    ∃ h : V.globalSectionsSmul τ ≫ nativePushPullLineUnit i V = 0,
      (ShortComplex.mk _ _ h).ShortExact := by
  obtain ⟨e,t⟩ := closed_transport V i i.ker rfl
  obtain ⟨z,s⟩ := principal_sequence V τ i.ker hI
  have hz : V.globalSectionsSmul τ ≫ nativePushPullLineUnit i V = 0 := by
    rw [← t,← Category.assoc,z,Limits.zero_comp]
  refine ⟨hz,ShortComplex.shortExact_of_iso ?_ s⟩
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e ?_ ?_
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  exact (Category.id_comp _).trans t.symm
end

section
/-! The kernel on global sections for the chosen closed immersion, before imposing any properness hypothesis. -/
open BiranII.NativeBasisShortExact EPI.ActualPrincipalSpecialization
variable {X C : Scheme.{u}} (V : X.Modules) [V.IsQuasicoherent] (τ : Γ(X,⊤))
    [Mono (V.globalSectionsSmul τ)]
open BiranII.NativeGroundSectionsKernel BiranII.NativePushforwardGlobalSectionsCokernel

set_option maxRecDepth 3000 in
theorem regular_kernel (i : C ⟶ X) [IsClosedImmersion i]
    (hI : ∀ U : X.affineOpens, i.ker.ideal U = Ideal.span {(X.presheaf.map U.val.leTop.op τ)})
    (k : Type u) [CommRing k] [X.Over (Spec (.of k))] :
    Function.Injective (fun x : Γ(V,⊤) => τ • x) ∧
    ∀ x : Γ(V,⊤), i.pullbackSections V ⊤ x = 0 ↔ ∃ z, τ • z = x := by
  obtain ⟨hz,hs⟩ := regular_sequence V τ i hI
  let S := ShortComplex.mk (V.globalSectionsSmul τ) (nativePushPullLineUnit i V) hz
  let β := nativeActualGroundSectionsMap k (nativePushPullLineUnit i V)
  obtain ⟨e,he⟩ := actual_native_ground_sections_kernel k S hs
  have d (x : Γ(V,⊤)) : (e x).val = τ • x :=
    (he x).trans (globalSectionsSmul_app_top_apply V τ x)
  constructor
  · intro x y h
    exact e.injective (Subtype.ext ((d x).trans (h.trans (d y).symm)))
  intro x
  change β x = 0 ↔ _
  constructor
  · intro hx
    let z : LinearMap.ker β := ⟨x,hx⟩
    obtain ⟨y,hy⟩ := e.surjective z
    exact ⟨y,(d y).symm.trans (congrArg Subtype.val hy)⟩
  rintro ⟨y,rfl⟩
  rw [← d y]
  exact (e y).property
end

section
/-! Apply the result to a Cartesian closed fibre. Multiplication is the scalar action of the original power series parameter. -/
variable {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ Y} [C.Over (Spec (.of K))]
    (a : IsPullback i (C ↘ Spec (.of K)) (Y ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
include a

set_option maxRecDepth 3000 in
theorem trait_kernel (V : Y.Modules) [V.IsQuasicoherent]
    [Mono (V.globalSectionsSmul (baseRingToGlobalSections (PowerSeries K) Y PowerSeries.X))] :
    Function.Injective (fun x : Γ(V,⊤) => (PowerSeries.X : PowerSeries K) • x) ∧
    ∀ x : Γ(V,⊤), i.pullbackSections V ⊤ x = 0 ↔ ∃ z, (PowerSeries.X : PowerSeries K) • z = x := by
  have : IsClosedImmersion i := closed_immersion a
  let τ := baseRingToGlobalSections (PowerSeries K) Y (PowerSeries.X : PowerSeries K)
  have e (z : Γ(V,⊤)) : (PowerSeries.X : PowerSeries K) • z = τ • z :=
    base_smul_globalSections (PowerSeries K) Y V PowerSeries.X z
  simp_rw [e]
  exact regular_kernel V τ i (trait_generator a) (PowerSeries K)
end

section
/-! Lift classes of a parameter-regular coherent sheaf on the proper coarse family. The cohomology vanishing concerns only the special curve. -/
variable {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ Y} [C.Over (Spec (.of K))]
    (a : IsPullback i (C ↘ Spec (.of K)) (Y ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
variable [IsProper (Y ↘ Spec (.of (PowerSeries K)))]
    (V : Y.Modules) [V.IsFinitePresentation]
    [Mono (V.globalSectionsSmul (baseRingToGlobalSections (PowerSeries K) Y PowerSeries.X))]
include a
open TauCeti.AlgebraicGeometry.Scheme.Modules

omit a in
theorem parameter_radical (K : Type u) [Field K] :
    (PowerSeries.X : PowerSeries K) ∈ Ring.jacobson (PowerSeries K) := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal,PowerSeries.maximalIdeal_eq_span_X]
  exact Ideal.mem_span_singleton_self _

set_option maxRecDepth 3500 in
theorem lift_coherent (q : ℕ) (hw : Subsingleton (Cohomology ((pullback i).obj V) (q+1))) :
    let _ : IsClosedImmersion i := closed_immersion a
    Subsingleton (Cohomology V (q+1)) ∧ Function.Surjective (closedRestriction V i q) := by
  intro h
  have : IsClosedImmersion i := h
  obtain ⟨z,s⟩ := regular_sequence V
    (baseRingToGlobalSections (PowerSeries K) Y PowerSeries.X) i (trait_generator a)
  let e (n : ℕ) :=
    (cohomologyPushforwardIso i ((pullback i).obj V) n).addCommGroupIsoToAddEquiv
  have ht : Subsingleton (Cohomology (nativePushPullLine i V) (q+1)) :=
    (e (q+1)).injective.subsingleton
  obtain ⟨v,r⟩ := vanish_lift V (parameter_radical K) s q ht
  exact ⟨v,(e q).surjective.comp r⟩

theorem lift_coherent_on_curve [C.IsProjectiveOver K] (hc : topologicalKrullDim C < (2 : ℕ)) :
    let _ : IsClosedImmersion i := closed_immersion a
    Subsingleton (Cohomology V 2) ∧ Function.Surjective (closedRestriction V i 1) :=
  lift_coherent a V 1
    (subsingleton_cohomology_of_topologicalKrullDim_lt K ((pullback i).obj V) hc)
end

end
end EPI.FastChain.Specialization
