import EPIPaperICommonSymmetricFreeMovingPencil

/-! The double point criterion and a witness to the moving-zero lemma on the fixed genus two curve -/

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
/-! A section vanishing on twice a Cartier point lifts through its ideal with zero residue -/
include P in
theorem double_lifts (d : Scheme.Modules.isFiniteLocallyFree X V)
    (s : Γ(V,⊤)) (a : (J^2).subschemeι.pullbackSectionsLE V ⊤ ⊤
      (J^2).subschemeι.preimage_top.ge s = 0) :
    ∃ y : Γ(V ⊗ J.sheaf,⊤), (includeIdeal V J).app ⊤ y = s ∧
      J.subschemeι.pullbackSectionsLE (V ⊗ J.sheaf) ⊤ ⊤ J.subschemeι.preimage_top.ge y = 0 := by
  let G : FiniteLocallyFreeSheaf X := ⟨V,d⟩
  let T : FiniteLocallyFreeSheaf X := ⟨V ⊗ J.sheaf,
    (Scheme.Modules.isFiniteLocallyFree X).prop_tensor d
      ((InvertibleSheaf.toFiniteLocallyFree X).obj P.toInvertibleSheaf).property⟩
  let H := J^2
  have e : J * J = H := (pow_two _).symm
  let _ : IsIso (J.sheafMul J) := isIso_sheafMul _ P
  let μ : (V ⊗ J.sheaf) ⊗ J.sheaf ⟶ V ⊗ H.sheaf :=
    (α_ V J.sheaf J.sheaf).hom ≫ V ◁ (J.sheafMul J ≫ eqToHom (congrArg sheaf e))
  have i : IsIso μ := by unfold μ; infer_instance
  obtain ⟨v,k,_⟩ := (actual_native_closed_bundle_section_kernel H G s).mp a
  obtain ⟨x,r⟩ := (ConcreteCategory.bijective_of_isIso (μ.app ⊤)).surjective v
  let y := (includeIdeal (V ⊗ J.sheaf) J).app ⊤ x
  refine ⟨y,?_,(actual_native_closed_bundle_section_kernel J T y).mpr
    ⟨x,rfl,fun _ h => idealApp_injective J T h⟩⟩
  have m : includeIdeal (V ⊗ J.sheaf) J ≫ includeIdeal V J = μ ≫ includeIdeal V H :=
    actual_native_double_ideal_inclusion V J H e
  have n := congrArg (fun f => (Scheme.Modules.Hom.app (X:=X) f ⊤) x) m
  exact n.trans
    (show (μ ≫ includeIdeal V H).app ⊤ x = s by
      change (includeIdeal V H).app ⊤ (μ.app ⊤ x) = s
      rw [r]
      exact k)
end

section
/-! Injectivity on the twisted kernel is already the vanishing test on the double point -/
include P in
theorem test_from_twist (q : V ⟶ W) (d : Scheme.Modules.isFiniteLocallyFree X V)
    (j : Function.Injective (fun s : kernelAt K I J q =>
      J.subschemeι.pullbackSectionsLE (V ⊗ J.sheaf) ⊤ ⊤ J.subschemeι.preimage_top.ge s.val))
    (s : Γ(V,⊤)) (h : projectedZero I q s)
    (v : (J^2).subschemeι.pullbackSectionsLE V ⊤ ⊤ (J^2).subschemeι.preimage_top.ge s = 0) :
    s = 0 := by
  obtain ⟨t,a,b⟩ := double_lifts P d s v
  have c : t ∈ kernelAt K I J q := (kernel_mem I q t).mpr (a.symm ▸ (marked_mem I q s).mpr h)
  have i : (⟨t,c⟩ : kernelAt K I J q) = 0 := j (b.trans (map_zero _).symm)
  have y : t = 0 := congrArg Subtype.val i
  rw [← a,y]
  exact map_zero (ConcreteCategory.hom ((includeIdeal V J).app ⊤))
end

section
/-! On a genus two curve the four rank conditions are equivalent to one double point test -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
open EPI.Incidence.Coble.CurveEuler

theorem ranks_iff_double [GeometricallyConnected (X ↘ Spec (.of K))]
    (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (e : M.eulerDegree K = 9) (u : HasGenus (X ↘ Spec (.of K)) 2)
    (D : I.IsEffectiveCartier) (t : D.toInvertibleSheaf.eulerDegree K = -3) :
    movingZeroRanks K I o.ker R.p ↔ doubleTest I o R.p := by
  constructor
  · intro r
    have c : Scheme.Modules.isFiniteLocallyFree X R.E :=
      (Scheme.Modules.isFiniteLocallyFree X).prop_X₂_of_shortExact R.short
        (Scheme.Modules.isFiniteLocallyFree X).prop_unit ((InvertibleSheaf.toFiniteLocallyFree X).obj M).property
    have z := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      (s:=o) (f:=X ↘ Spec (.of K)) (hs:=h)).isEffectiveCartier
    exact test_from_twist z I R.p c r.2.2.2.1
  intro a
  let _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨_,r⟩ := u
  exact ranks_on_twist (M:=M) R I o h (sharp_of_double (M:=M) R _ o h a e r D t).1 a
end

section
/-! A witness of the complete set of moving-zero conditions on any smooth proper genus two curve -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
open EPI.Incidence.Coble.CurveEuler
variable (p : Spec (.of K) ⟶ X)

def hasMovingZero (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (M : InvertibleSheaf X) (I : X.IdealSheafData) : Prop :=
  ∃ q : Spec (.of K) ⟶ X, q ≫ (X ↘ Spec (.of K)) = 𝟙 _ ∧
    q (closedPoint K) ∉ I.support ∧
    ∃ (H : q.ker.IsEffectiveCartier)
      (T : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj),
      movingZeroRanks K (I^3) q.ker T.p ∧
      genericMember K (I^3) q.ker T.p ∧ containsGood K (I^3) q.ker T.p ∧
      Function.Surjective (EPI.NativeProjectedFixedObstruction.map K (I^3) T) ∧
      doubleTest (I^3) q T.p ∧ matchedMember M T (I^3) q ∧
      (saturatedSections (T.E ⊗ q.ker.sheaf) → twoArrows K H (I^3) T.p)

theorem actual_moving_zero [CharZero K] [IsAlgClosed K]
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (e : M.eulerDegree K = 9) (u : HasGenus (X ↘ Spec (.of K)) 2) :
    hasMovingZero K M p.ker := by
  let _ := TauCeti.geometricallyConnected_of_section hp
  obtain ⟨C,d⟩ := point_power_degree p hp 3
  obtain ⟨q,z,n,H,T,f,a,m,b⟩ := exists_for_nine p hp e u
  obtain ⟨l,g⟩ := fixed_moving_zero (M:=M) T _ q z a m e u C d
  exact ⟨q,z,n,H,T,l,one_good_suffices (M:=M) T _ q z l g,g,f,a,m,b⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
