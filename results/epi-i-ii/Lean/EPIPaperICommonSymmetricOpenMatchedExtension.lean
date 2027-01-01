import EPIPaperICommonSymmetricGeneralPole
import EPIPaperICommonSymmetricMovingZero

/-! For every general test point an actual nonsplit extension has the four ranks and a zero-free general section -/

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
/-! Transport a jet test across an isomorphism of the source sheaves -/
theorem transport_jet (e : V ≅ W)
    (h : Function.Injective (g.pullbackSectionsLE V ⊤ ⊤ g.preimage_top.ge)) :
    Function.Injective (g.pullbackSectionsLE W ⊤ ⊤ g.preimage_top.ge) := by
  intro x y t
  apply (ConcreteCategory.bijective_of_isIso (e.inv.app ⊤)).injective
  apply h
  have a := g.pullbackSectionsLE_naturality W ⊤ ⊤ g.preimage_top.ge e.inv x
  have b := g.pullbackSectionsLE_naturality W ⊤ ⊤ g.preimage_top.ge e.inv y
  exact a.symm.trans ((congrArg (fun z : Γ((Scheme.Modules.pullback g).obj W,⊤) =>
    ((Scheme.Modules.pullback g).map e.inv).app ⊤ z) t).trans b)
end

section
/-! One fixed auxiliary pole suffices for the open set of test points -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
open EPI.NativeLinePencilOrdinaryJetOpen EPI.NativeTwoSectionPointKernel EPI.NativeCurveFinitePointAvoidance
open EPI.Incidence.Coble.CurveEuler
variable [CharZero K] [IsAlgClosed K] [GeometricallyConnected (X ↘ Spec (.of K))]
  (p r : Spec (.of K) ⟶ X) (L N : InvertibleSheaf X)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open EPI.NativeChosenPolePencils EPI.NativeMovingPoleMatchingSection EPI.NativeFixedPoleDoublePoint

theorem open_matched_test (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (e : M.eulerDegree K = 9) (u : finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2)
    (D : (p.ker^3).IsEffectiveCartier) (t : D.toInvertibleSheaf.eulerDegree K = -3) :
    onCurveOpen K fun q => q (closedPoint K) ≠ p (closedPoint K) ∧
      ∃ T : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj,
        doubleTest (p.ker^3) q T.p ∧ matchedMember M T (p.ker^3) q := by
  obtain ⟨r,hr,n,_,E,h,c,g,d,z,_,_⟩ := actual_native_chosen_pole_pencils K p hp u M e D t
  let L := E.toInvertibleSheaf.dual
  let W := M.tensorProduct D.toInvertibleSheaf
  let N := W.tensorProduct E.toInvertibleSheaf
  let i := InvertibleSheaf.tensorProductObjIso M D.toInvertibleSheaf
  let j := InvertibleSheaf.tensorProductObjIso W E.toInvertibleSheaf ≪≫
    whiskerRightIso i (r.ker^3).sheaf
  apply (open_simple_pole p r L N hp hr g d z).transfer
  rintro q hq ⟨a,b,f,k,l,l₁,l₂,lP,lR,hfin⟩
  have m := transport_jet (q.ker^2).subschemeι j k
  obtain ⟨y,_,hy,cover,_,θ,H⟩ := actual_native_moving_pole_matching_section
    K u p r q hp hr hq n b M L e D t l lP lR hfin
  obtain ⟨v,w,S,_,B,_,_,s,_,_,_,ev⟩ :=
    actual_native_fixed_pole_double_point K M e u p r q hp hr hq a b D E t h c θ f m
  have pass := actual_native_matched_pole_first_order K r q hr hq b M (p.ker^3)
    E v w S θ l y l₁ l₂ hy cover H
  refine ⟨a,_,?_,_,_,l,y,pass⟩
  exact test_of_bijective (M:=M) _ _ q B s ev
end

section
/-! A test point off the mark is disjoint even from its third neighbourhood -/
variable [IsSeparated (X ↘ Spec (.of K))] (p : Spec (.of K) ⟶ X)

theorem separate_third (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (ho : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (n : o (closedPoint K) ≠ p (closedPoint K)) :
    o (closedPoint K) ∉ p.ker.support ∧ o (closedPoint K) ∈ o.ker.support ∧
    o.ker.comap (p.ker ^ 3).subschemeι = ⊤ := by
  have supp (x : Spec (.of K) ⟶ X) (r : x ≫ (X ↘ Spec (.of K)) = 𝟙 _) :
      (x.ker.support : Set X) = {x (closedPoint K)} := by
    let _ : IsClosedImmersion x := x.isClosedImmersion_of_comp_eq_id r
    rw [Scheme.Hom.support_ker,x.isClosedEmbedding.isClosed_range.closure_eq]
    exact Set.range_eq_singleton (fun i => congrArg x (Subsingleton.elim i (closedPoint K)))
  refine ⟨?_,?_,(comap_eq_top_iff _ _).mpr (top_unique ?_)⟩
  · change o (closedPoint K) ∉ (p.ker.support : Set X)
    rwa [supp p hp,Set.mem_singleton_iff]
  · change o (closedPoint K) ∈ (o.ker.support : Set X)
    rw [supp o ho]
    exact rfl
  intro x _ c
  have z : (p.ker^3).subschemeι x ∈ ((p.ker^3).support : Set X) :=
    (p.ker^3).range_subschemeι.subset ⟨x,rfl⟩
  have y : (p.ker^3).subschemeι x ∈ (o.ker.support : Set X) := c
  rw [support_pow _ 3 (by decide),supp p hp,Set.mem_singleton_iff] at z
  rw [supp o ho,Set.mem_singleton_iff] at y
  exact n (y.symm.trans z)
end

section
/-! The unsplit degree-nine extension with the four ranks and a general zero-free section -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
open EPI.NativeLinePencilOrdinaryJetOpen EPI.NativeTwoSectionPointKernel EPI.NativeCurveFinitePointAvoidance
open EPI.Incidence.Coble.CurveEuler
variable (p r : Spec (.of K) ⟶ X) (L N : InvertibleSheaf X)

/-- All clauses refer to the very same extension and the direction of its subline. -/
structure PassesAt (M : InvertibleSheaf X) (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
    (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj) : Prop where
  ranks : movingZeroRanks K (I^3) o.ker R.p
  general : genericMember K (I^3) o.ker R.p
  nonempty : containsGood K (I^3) o.ker R.p
  obstruction : Function.Surjective (EPI.NativeProjectedFixedObstruction.map K (I^3) R)
  double : doubleTest (I^3) o R.p
  matched : matchedMember M R (I^3) o
  pair : ∀ H : o.ker.IsEffectiveCartier,
    saturatedSections (R.E ⊗ o.ker.sheaf) → twoArrows K H (I^3) R.p
  seven : let _ : Module K Γ(R.E,⊤) := globalSectionsBaseModule K X R.E
          finrank K Γ(R.E,⊤) = 7
  five : finrank K Γ(R.E ⊗ o.ker.sheaf,⊤) = 5
  nonsplit : ¬ ∃ r : M.obj ⟶ R.E, r ≫ R.p = 𝟙 M.obj

/-- This version includes the base field condition on the moving point. -/
def goodPoint (M : InvertibleSheaf X) (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X) : Prop :=
  o ≫ (X ↘ Spec (.of K)) = 𝟙 _ ∧ o (closedPoint K) ∉ I.support ∧
    ∃ R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj, PassesAt M I o R

theorem general_test_point [CharZero K] [IsAlgClosed K]
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (e : M.eulerDegree K = 9) (u : HasGenus (X ↘ Spec (.of K)) 2) :
    onCurveOpen K (goodPoint M p.ker) := by
  let _ := TauCeti.geometricallyConnected_of_section hp
  obtain ⟨C,d⟩ := point_power_degree p hp 3
  have uu := u
  obtain ⟨_,g⟩ := uu
  apply (open_matched_test (M:=M) p hp e g C d).transfer
  rintro q hq ⟨n,T,a,b⟩
  obtain ⟨w,i,off⟩ := separate_third q p hp hq n
  obtain ⟨l,r⟩ := fixed_moving_zero (M:=M) T _ q hq a b e u C d
  obtain ⟨s,f,z⟩ := counts_and_nonsplit (M:=M) T _ q hq e u C d a
  let _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have k := (sharp_of_double (M:=M) T _ q hq a e g C d).2
  exact ⟨hq,w,T,l,one_good_suffices (M:=M) T _ q hq l r,r,k,a,b,
    fun H => arrows_of_double (M:=M) H T _ q hq a e g C d b (pow_one _).symm i off,s,f,z⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
