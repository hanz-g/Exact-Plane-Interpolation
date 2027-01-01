import EPIPaperICommonSymmetricReflag

/-! A nowhere zero lift by avoiding only the zeros of a single quotient section -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
open AffineParameters
variable {A : X.Modules} (D : EPI.ExtRow A T) (b : V ⟶ T)
open Lift (first)
variable {L : X.Modules} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open Hartogs Filter
attribute [local instance] openAlgebra globalSectionsBaseModule
attribute [local instance 2100] Field.toCommRing
variable {σ : Type} (v : σ → (V ⟶ T)) (a : σ → K)
open TauCeti.AlgebraicGeometry
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable (I : X.IdealSheafData)
open Module
attribute [local instance] Presented.split_qc Presented.pull_qc
open TauCeti.AlgebraicGeometry.Scheme.Modules
attribute [local instance] cohomologyBaseModule
open EPI.ActualNormalConnecting Branch
variable (K)
variable {B N M : InvertibleSheaf X}
open LineExtension Scheme.IdealSheafData IsLocalRing EPI.NativeMatchedPoleFirstOrder
open EPI.Incidence.Coble.CurveEuler
variable {J : X.IdealSheafData}
open EPI.NativeCurveFinitePointAvoidance
variable (R : EPI.ExtRow B.obj N.obj)

section
/-! Changing a bundle section on finitely many fibres by a single scalar -/
namespace Presented

theorem fibre_avoid (s t : Γ(V,⊤)) (x : X)
    (h : (X.fromSpecResidueField x).pullbackSections V ⊤ t ≠ 0) :
    ∀ᶠ c : K in cofinite, (X.fromSpecResidueField x).pullbackSections V ⊤ (s + c • t) ≠ 0 := by
  let p := X.fromSpecResidueField x
  let Z := Spec (X.residueField x)
  let D : Z.Modules := (Scheme.Modules.pullback p).obj V
  let ev := p.pullbackSectionsLE V ⊤ ⊤ p.preimage_top.ge
  let a : K →+* Γ(Z,⊤) := (p.appLE ⊤ ⊤ p.preimage_top.ge).hom.comp (baseRingToGlobalSections K X)
  let : Module K Γ(D,⊤) := Module.compHom _ a
  have ht : ev t ≠ 0 := by rw [← p.pullbackSectionsLE_top] at h; exact h
  have he (c : K) : ev (s + c • t) = ev s + c • ev t :=
    (map_add ev _ _).trans (congrArg (ev s + ·)
      ((congrArg ev (Scheme.Modules.base_smul_globalSections K X V c t)).trans
        (ev.map_smulₛₗ _ _)))
  have u : ev s ≠ 0 ∨ ev t ≠ 0 := Or.inr ht
  filter_upwards [EPI.MovingZero.avoid_one (K:=K) u] with c hc
  intro h
  rw [← p.pullbackSectionsLE_top] at h
  exact hc ((he c).symm.trans h)
end Presented
end

section
/-! A nonzero value in the subline stays nonzero inside the middle bundle -/
namespace Presented

theorem fibre_inclusion (s : Γ(B.obj,⊤)) (x : X) (u : x ∈ B.obj.nonvanishingLocus s) :
    (X.fromSpecResidueField x).pullbackSections R.E ⊤ (R.i.app ⊤ s) ≠ 0 := by
  have _ : R.E.IsQuasicoherent :=
    (Scheme.Modules.isQuasicoherent X).prop_X₂_of_shortExact R.short inferInstance inferInstance
  obtain ⟨C,hc,⟨l⟩⟩ := line_around B x
  obtain ⟨O,k,h,d,⟨n⟩⟩ := line_affine N hc
  let f := l.restrict (homOfLE d)
  obtain ⟨b,t⟩ := adapted_exists R.short k f n
  let g := X.fromSpecResidueField x
  have v : ⊤ ≤ g ⁻¹ᵁ O := fun y _ => by
    change (X.fromSpecResidueField x) y ∈ O
    rwa [X.fromSpecResidueField_apply]
  obtain ⟨e,r⟩ := fibre_basis (V:=R.E) k b g v
  have p : g.pullbackSectionsLE B.obj O ⊤ v (B.obj.presheaf.map O.leTop.op s) ≠ 0 := by
    rw [g.pullbackSectionsLE_map _ _ _ g.preimage_top.ge]
    exact (mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ (Opens.mem_top x)).mp u
  intro w
  rw [← g.pullbackSectionsLE_top] at w
  have j : g.pullbackSectionsLE R.E O ⊤ v
      (R.i.app O (B.obj.presheaf.map O.leTop.op s)) = 0 := by
    rw [R.i.naturality_apply,g.pullbackSectionsLE_map _ _ _ g.preimage_top.ge]
    exact w
  obtain ⟨a,y⟩ := f.synthesis.surjective (B.obj.presheaf.map O.leTop.op s)
  change a • f.section₀ = _ at y
  rw [← y,R.i.app_smul,t.includes] at j
  have i := ((g.pullbackSectionsLE R.E O ⊤ v).map_smulₛₗ a (b false)).symm.trans j
  rw [← r] at i
  have z := congrArg (fun s => e.repr s false) i
  erw [e.repr.map_smul,e.repr_self,Finsupp.smul_apply,Finsupp.single_eq_same,
    smul_eq_mul,mul_one,map_zero,Finsupp.zero_apply] at z
  apply p
  rw [← y,(g.pullbackSectionsLE B.obj O ⊤ v).map_smulₛₗ,z,zero_smul]
end Presented
end

section
/-! Vanishing of H¹ of the subline suffices for lifting any section -/
namespace Presented

theorem lift_one (a : Subsingleton (Cohomology B.obj 1)) (s : Γ(N.obj,⊤)) :
    ∃ x : Γ(R.E,⊤), R.p.app ⊤ x = s := by
  let F : X.Modules ≌ X.Modules := CategoryTheory.Equivalence.refl
  have k : R.evaluate (F:=F) (B:=𝟙_ X.Modules) (Iso.refl _) (arrowOf N.obj s) =
      R.evaluate (F:=F) (B:=𝟙_ X.Modules) (Iso.refl _) 0 := a.elim _ _
  obtain ⟨m,h⟩ := EPI.ExtRow.lift_difference (F:=F) (B:=𝟙_ X.Modules) (Iso.refl _) R
    (arrowOf N.obj s) 0 k
  rw [sub_zero] at h
  exact ⟨m.app ⊤ (1 : Γ(X,⊤)),(congrArg (fun f : 𝟙_ X.Modules ⟶ N.obj =>
    f.app ⊤ (1 : Γ(X,⊤))) h).trans (value_arrow _ _)⟩
end Presented
end

section
/-! A single nonzero quotient section admits a nowhere vanishing lift -/
namespace Presented

variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]

theorem free_lift [Infinite K] (a : Subsingleton (Cohomology B.obj 1))
    (d : B.IsGloballyGenerated) (s : Γ(N.obj,⊤)) (h : s ≠ 0) :
    ∃ x : Γ(R.E,⊤), R.p.app ⊤ x = s ∧ zeroFree R.E x := by
  classical
  obtain ⟨x,b⟩ := lift_one (B:=B) (N:=N) R a s
  let Z := ((N.obj.nonvanishingLocus s : Set X)ᶜ)
  have n : Z.Finite := (actual_native_line_nonzero_section_finite_zero_support K N s h).1
  obtain ⟨t,u⟩ := actual_native_globally_generated_line_finite_nonvanishing K B d n.toFinset
  let y := R.i.app ⊤ t
  have f (i : X) (j : i ∈ n.toFinset) :
      ∀ᶠ c : K in cofinite, (X.fromSpecResidueField i).pullbackSections R.E ⊤ (x + c • y) ≠ 0 :=
    fibre_avoid K x y i (fibre_inclusion (B:=B) (N:=N) R t i (u i j))
  obtain ⟨c,k⟩ := ((eventually_all_finset n.toFinset).mpr f).exists
  have m : R.p.app ⊤ y = 0 := congrArg (fun l : B.obj ⟶ N.obj => l.app ⊤ t) R.w
  have r : R.p.app ⊤ (x + c • y) = s := by
    change linear K R.p (x + c • y) = s
    rw [map_add,LinearMap.map_smul]
    change R.p.app ⊤ x + c • R.p.app ⊤ y = _
    rw [m,b,smul_zero,add_zero]
  refine ⟨_,r,?_⟩
  intro i v
  by_cases e : i ∈ Z
  · exact k i (n.mem_toFinset.mpr e) v
  have w : i ∈ N.obj.nonvanishingLocus s := not_not.mp e
  apply (mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ (Opens.mem_top i)).mp w
  rw [← r]
  rw [← (X.fromSpecResidueField i).pullbackSectionsLE_top] at v
  exact zero_under_map _ R.p _ v
end Presented
end

section
/-! Generation and first cohomology of the kernel line in genus two -/
namespace Presented

variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (p : Spec (.of K) ⟶ X)

theorem generated [IsAlgClosed K] (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (B : InvertibleSheaf X) (h : 4 ≤ B.eulerDegree K) :
    B.IsGloballyGenerated ∧ Subsingleton (Cohomology B.obj 1) := by
  let _ := TauCeti.geometricallyConnected_of_section hp
  let _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  let _ : RelativeDimensionLE 1 (X ↘ Spec (.of K)) := relativeDimensionLE_of_smoothOfRelativeDimension 1 _
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  obtain ⟨m,k⟩ := g
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) := m
  change finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2 at k
  exact ⟨actual_native_high_degree_line_globally_generated K B (by rw [k]; exact h),
    InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree B
      (by rw [k]; omega)⟩
end Presented
end

section
/-! A nonzero section with a prescribed zero jet from the Euler characteristic -/
namespace Presented

variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (p : Spec (.of K) ⟶ X)

theorem prescribed_zero (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (N : InvertibleSheaf X)
    (n : ℕ) (hn : n ≠ 0) (d : (n : ℤ) + 2 ≤ N.eulerDegree K) :
    ∃ s : Γ(N.obj,⊤), s ≠ 0 ∧ let a := (p.ker ^ n).subschemeι
      a.pullbackSectionsLE N.obj ⊤ ⊤ a.preimage_top.ge s = 0 := by
  let J := p.ker ^ n
  let _ : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : J.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  obtain ⟨i,u⟩ := count_line_jet J p hp n hn rfl N
  let F := restrictSections (K:=K) J.subschemeι N.obj
  by_contra! a
  have v : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro s hs
    by_contra z
    exact a s z hs
  have l := LinearMap.finrank_le_finrank_of_injective v
  obtain ⟨m,t⟩ := g
  let _ : RelativeDimensionLE 1 (X ↘ Spec (.of K)) := relativeDimensionLE_of_smoothOfRelativeDimension 1 _
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) := m
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  have z := (eulerCharBelow_trivial_eq_one_sub_genus K (s:=p) hp).trans
    (congrArg (fun i : ℕ => 1 - (i : ℤ)) t)
  rw [InvertibleSheaf.eulerDegree,z,eulerCharBelow_two] at d
  change finrank K Γ(N.obj,⊤) ≤ finrank K (jetTarget J N.obj) at l
  rw [← (cohomologyZeroBaseLinearEquiv K X N.obj).finrank_eq,u] at l
  omega
end Presented
end

section
/-! An actual projected jet and a nowhere vanishing lift on a positive twist -/
namespace Presented

variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (p : Spec (.of K) ⟶ X)

theorem high_direction [IsAlgClosed K] [Infinite K] (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2)
    (h : 4 ≤ B.eulerDegree K) (n : ℕ) (hn : n ≠ 0)
    (d : (n : ℤ) + 2 ≤ N.eulerDegree K) :
    direction R.p (p.ker ^ n) := by
  obtain ⟨s,m,t⟩ := prescribed_zero K p hp g N n hn d
  obtain ⟨a,b⟩ := generated K p hp g B h
  obtain ⟨x,u,w⟩ := free_lift (B:=B) (N:=N) K R b a s m
  refine ⟨x,?_,w⟩
  unfold projectedZero
  rw [Scheme.Hom.pullbackSectionsLE_naturality,u]
  exact t
end Presented
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
