import EPIPaperICommonSymmetricJetAndPencil
import EPIPaperICommonSymmetricMarkedDegrees

/-! Projected ranks on sections of the two actual bundles -/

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
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
open Filter
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open Module
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel

section
/-! The two projected kernels, on sections of V and on sections of the actual twist V(-Q) -/
def markedKernel (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (I : X.IdealSheafData) (p : V ⟶ W) : Submodule K Γ(V,⊤) :=
  let _ : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  LinearMap.ker ((restrictSections (K:=K) I.subschemeι W).comp (linear K p))

theorem marked_mem (p : V ⟶ W) (s : Γ(V,⊤)) :
    s ∈ markedKernel K I p ↔ projectedZero I p s := by
  unfold projectedZero
  rw [Scheme.Hom.pullbackSectionsLE_naturality]
  exact Iff.rfl

abbrev kernelAt (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (I J : X.IdealSheafData) (p : V ⟶ W) : Submodule K Γ(V ⊗ J.sheaf,⊤) :=
  markedKernel K I (includeIdeal V J ≫ p)

theorem kernel_mem (p : V ⟶ W) (s : Γ(V ⊗ J.sheaf,⊤)) :
    s ∈ kernelAt K I J p ↔ (includeIdeal V J).app ⊤ s ∈ markedKernel K I p := Iff.rfl
end

section
/-! The literal twisted projected kernel is exactly the point kernel in B₀ -/
theorem twist_identifies_kernel (J : X.IdealSheafData) (d : Scheme.Modules.isFiniteLocallyFree X V)
    (p : V ⟶ W) (B₀ : Submodule K Γ(V,⊤)) (b : ∀ s, s ∈ B₀ ↔ projectedZero I p s)
    (B' : Submodule K B₀)
    (h : ∀ s : B₀, s ∈ B' ↔
      J.subschemeι.pullbackSectionsLE V ⊤ ⊤ J.subschemeι.preimage_top.ge s.val = 0) :
    ∃ a : kernelAt K I J p ≃ₗ[K] B',
      ∀ s, (a s).val.val = (includeIdeal V J).app ⊤ s.val := by
  let F : FiniteLocallyFreeSheaf X := ⟨V,d⟩
  have i := idealApp_injective J F
  let L := linear K (includeIdeal V J)
  have f (s : kernelAt K I J p) : L s.val ∈ B₀ :=
    (b _).mpr ((marked_mem I p _).mp ((kernel_mem I p _).mp s.property))
  have g (s : kernelAt K I J p) : (⟨L s.val,f s⟩ : B₀) ∈ B' :=
    (h _).mpr ((actual_native_closed_bundle_section_kernel J F _).mpr
      ⟨s.val,rfl,fun _ e => i e⟩)
  let a := ((L.comp (kernelAt K I J p).subtype).codRestrict B₀ f).codRestrict B' g
  have u : Function.Bijective a := by
    constructor
    · intro x y e
      exact Subtype.ext (i (congrArg (fun s : B' => s.val.val) e))
    · intro y
      obtain ⟨s,hs,_⟩ := (actual_native_closed_bundle_section_kernel J F y.val.val).mp
        ((h _).mp y.property)
      have m : s ∈ kernelAt K I J p := by
        apply (kernel_mem I p s).mpr
        exact (marked_mem I p _).mpr ((b _).mp (show L s ∈ B₀ from
          (show L s = y.val.val from hs).symm ▸ y.val.property))
      exact ⟨⟨s,m⟩,Subtype.ext (Subtype.ext hs)⟩
  exact ⟨LinearEquiv.ofBijective a u,fun _ => rfl⟩
end

section
/-! Identify derivative readout with evaluation on the actual twisted sections -/
theorem read_twisted_evaluation (J : X.IdealSheafData) [J.subscheme.Over (Spec (.of K))]
    [J.subschemeι.IsOver (Spec (.of K))] (r : Scheme.Modules.isFiniteLocallyFree X V)
    (p : V ⟶ W) (B₀ : Submodule K Γ(V,⊤)) (b : ∀ s, s ∈ B₀ ↔ projectedZero I p s)
    (B' : Submodule K B₀)
    (h : ∀ s : B₀, s ∈ B' ↔
      J.subschemeι.pullbackSectionsLE V ⊤ ⊤ J.subschemeι.preimage_top.ge s.val = 0)
    (d : B' →ₗ[K] Γ((Scheme.Modules.pullback J.subschemeι).obj (V ⊗ J.sheaf),⊤))
    (u : Function.Bijective d)
    (q : ∀ s : B', ∃! t : Γ(V ⊗ J.sheaf,⊤), (includeIdeal V J).app ⊤ t = s.val.val ∧
      d s = J.subschemeι.pullbackSectionsLE (V ⊗ J.sheaf) ⊤ ⊤ J.subschemeι.preimage_top.ge t) :
    finrank K (kernelAt K I J p) = finrank K B' ∧
    Function.Bijective (fun s : kernelAt K I J p =>
      J.subschemeι.pullbackSectionsLE (V ⊗ J.sheaf) ⊤ ⊤ J.subschemeι.preimage_top.ge s.val) := by
  obtain ⟨a,f⟩ := twist_identifies_kernel I J r p B₀ b B' h
  have inj := idealApp_injective J (show FiniteLocallyFreeSheaf X from ⟨V,r⟩)
  refine ⟨a.finrank_eq,?_⟩
  convert u.comp a.bijective using 1
  funext s
  obtain ⟨t,⟨k,e⟩,_⟩ := q (a s)
  have z : t = s.val := inj (k.trans (f s))
  exact z ▸ e.symm
end

section
/-! The four ranks in the moving-zero lemma on the two indicated spaces of sections -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]

def movingZeroRanks (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (I J : X.IdealSheafData) (p : V ⟶ W) : Prop :=
  let j := J.subschemeι
  finrank K (markedKernel K I p) = 4 ∧
  finrank K (kernelAt K I J p) = 2 ∧
  Function.Surjective (fun x : markedKernel K I p =>
    j.pullbackSectionsLE V ⊤ ⊤ j.preimage_top.ge x.val) ∧
  Function.Bijective (fun s : kernelAt K I J p =>
    j.pullbackSectionsLE (V ⊗ J.sheaf) ⊤ ⊤ j.preimage_top.ge s.val)

theorem ranks_on_twist (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (f : FourData K R.E M.obj I R.p) (a : doubleTest I o R.p) :
    movingZeroRanks K I o.ker R.p := by
  let _ : Module K Γ(R.E,⊤) := globalSectionsBaseModule K X R.E
  obtain ⟨B,_,m,b,k,_,_,d⟩ := actual_native_projected_kernel_double_point_bijective K M R I o h f a
  have y : B = markedKernel K I R.p := by
    ext t
    exact (b t).trans (marked_mem I R.p t).symm
  subst B
  obtain ⟨_,_,p,A,n,g,r⟩ := (actual_native_projected_kernel_point_evaluation K M R o h).data _ k d
  obtain ⟨l,u,v⟩ := actual_native_projected_kernel_first_order_evaluation K M R o h _ A g d.1 r
  let J := o.ker^1
  let _ : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : J.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have c : Scheme.Modules.isFiniteLocallyFree X R.E :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_X₂_of_shortExact R.short
      (Scheme.Modules.isFiniteLocallyFree X).prop_unit ((InvertibleSheaf.toFiniteLocallyFree X).obj M).property
  have z := read_twisted_evaluation I J c R.p _ b A r l u v
  have i : movingZeroRanks K I J R.p := ⟨k,z.1.trans g,p,z.2⟩
  simpa only [J,pow_one] using i
end

section
/-! A single everywhere nonzero element of the literal projected kernel in V(-Q) -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]

def containsGood (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (I J : X.IdealSheafData) (p : V ⟶ W) : Prop :=
  ∃ t : kernelAt K I J p, ∀ x : X,
    (X.fromSpecResidueField x).pullbackSections (V ⊗ J.sheaf) ⊤ t.val ≠ 0

theorem good_on_twist (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (f : FourData K R.E M.obj I R.p) (a : doubleTest I o R.p) (s : matchedMember M R I o) :
    containsGood K I o.ker R.p := by
  let _ : Module K Γ(R.E,⊤) := globalSectionsBaseModule K X R.E
  obtain ⟨B,_,m,b,k,_,_,d⟩ := actual_native_projected_kernel_double_point_bijective K M R I o h f a
  obtain ⟨L,g,l,y,v⟩ := s
  obtain ⟨A,_,_,_,_,_,_,z,_,_,_,t,r,_,w⟩ := v.data B k d b
  have c : t ∈ kernelAt K I (o.ker^1) R.p := by
    apply (kernel_mem I R.p t).mpr
    apply (marked_mem I R.p _).mpr
    exact (b _).mp (r.symm ▸ z.val.property)
  have e : containsGood K I (o.ker^1) R.p := ⟨⟨t,c⟩,w⟩
  simpa only [pow_one] using e
end

section
/-! A vanishing test on the extension and a single lifted section give all four actual ranks and a good member -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
open EPI.Incidence.Coble.CurveEuler
variable [GeometricallyConnected (X ↘ Spec (.of K))]

theorem fixed_moving_zero (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (a : doubleTest I o R.p) (s : matchedMember M R I o)
    (e : M.eulerDegree K = 9) (u : HasGenus (X ↘ Spec (.of K)) 2)
    (D : I.IsEffectiveCartier) (t : D.toInvertibleSheaf.eulerDegree K = -3) :
    movingZeroRanks K I o.ker R.p ∧ containsGood K I o.ker R.p := by
  let _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨_,r⟩ := u
  have f := (sharp_of_double (M:=M) R _ o h a e r D t).1
  exact ⟨ranks_on_twist (M:=M) R I o h f a,good_on_twist (M:=M) R I o h f a s⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
