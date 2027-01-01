import EPIPaperICommonSymmetricExtensionSpace

/-! A single three-dimensional restricted obstruction detects the four moving-zero ranks -/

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
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPI.ActualNormalConnecting.LineExtension
attribute [local instance] cohomologyBaseModule
open EPI.Incidence.Coble.CurveEuler

section
/-! The connecting map on a row twisted by a Cartier ideal and restricted to a second ideal -/
def twistRow (P : J.IsEffectiveCartier) : EPI.ExtRow (A ⊗ J.sheaf) (T ⊗ J.sheaf) where
  E := D.E ⊗ J.sheaf
  i := D.i ▷ J.sheaf
  p := D.p ▷ J.sheaf
  w := by
    let F := tensorRight J.sheaf
    exact (F.map_comp D.i D.p).symm.trans ((congrArg F.map D.w).trans (F.map_zero _ _))
  short := by
    let _ := twist_equiv P
    exact D.short.map_of_exact (tensorRight J.sheaf)

def obstructionAt (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (I : X.IdealSheafData) (P : J.IsEffectiveCartier) (D : EPI.ExtRow A T) :
    Γ((T ⊗ J.sheaf) ⊗ I.sheaf,⊤) →ₗ[K] Cohomology (A ⊗ J.sheaf) 1 :=
  EPI.NativeProjectedFixedObstruction.map K I (twistRow D P)

theorem obstruction_kernel (y : Γ((M.obj ⊗ J.sheaf) ⊗ I.sheaf,⊤)) :
    obstructionAt K I P R y = 0 ↔ ∃ x : Γ(R.E ⊗ J.sheaf,⊤),
      projectedZero I (twistRow R P).p x ∧
      (twistRow R P).p.app ⊤ x = (includeIdeal (M.obj ⊗ J.sheaf) I).app ⊤ y := by
  let S := twistRow R P
  exact (actual_native_projected_closed_jet K _ _ (lineOnTwist M P) I S.i S.p S.w S.short).2 y
end

section
/-! Twisting by a divisor disjoint from the mark preserves the projected-jet condition -/
include P in
theorem ideal_isIso_away (V : X.Modules) (r : J.comap g = ⊤) :
    IsIso ((Scheme.Modules.pullback g).map (includeIdeal V J)) := by
  let F := Scheme.Modules.pullback g
  let N := F.obj V
  let I : Y.IdealSheafData := ⊤
  obtain ⟨e,w⟩ := twist_iso g (H:=J) (C:=I) (N:=N) (M:=V)
    (Iso.refl N) r P (isEffectiveCartier_top Y)
  have a : IsIso (includeIdeal N I) := by
    have : IsIso I.sheafι := inferInstanceAs (IsIso (⊤ : Y.IdealSheafData).sheafι)
    have : IsIso (N ◁ I.sheafι) := (tensorLeft N).map_isIso I.sheafι
    unfold includeIdeal
    infer_instance
  have m : IsIso (e.hom ≫ F.map (includeIdeal V J)) := by
    rw [w]
    infer_instance
  exact IsIso.of_isIso_comp_left e.hom _

include P in
theorem mark_off_twist (r : J.comap I.subschemeι = ⊤) (p : V ⟶ W)
    (x : Γ(V ⊗ J.sheaf,⊤)) :
    projectedZero I p ((includeIdeal V J).app ⊤ x) ↔ projectedZero I (p ▷ J.sheaf) x := by
  let a := I.subschemeι
  let f := includeIdeal W J
  have h := ideal_isIso_away P a W r
  let y := (p ▷ J.sheaf).app ⊤ x
  have e : p.app ⊤ ((includeIdeal V J).app ⊤ x) = f.app ⊤ y :=
    congrArg (fun m : V ⊗ J.sheaf ⟶ W => m.app ⊤ x) (actual_includeIdeal_line_naturality J p)
  unfold projectedZero
  rw [a.pullbackSectionsLE_naturality _ ⊤ ⊤ a.preimage_top.ge p,
    a.pullbackSectionsLE_naturality _ ⊤ ⊤ a.preimage_top.ge (p ▷ J.sheaf),e,
    ← a.pullbackSectionsLE_naturality _ ⊤ ⊤ a.preimage_top.ge f]
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullback a).map f).app ⊤)).injective
end

section
/-! The projected obstruction detects twisted marked vanishing exactly -/
theorem marked_injective_iff (z : ∀ x : Γ((𝟙_ X.Modules) ⊗ J.sheaf,⊤), x = 0) :
    Function.Injective (obstructionAt K I P R) ↔
    ∀ x : Γ(R.E ⊗ J.sheaf,⊤), projectedZero I (twistRow R P).p x → x = 0 := by
  let S := twistRow R P
  let h := (actual_native_projected_closed_jet K _ _ (lineOnTwist M P) I S.i S.p S.w S.short).1
  rw [injective_iff_map_eq_zero]
  constructor
  · intro t x j
    obtain ⟨y,a,_⟩ := (h x).mp j
    have b : (includeIdeal (M.obj ⊗ J.sheaf) I).app ⊤ y = S.p.app ⊤ x := a
    have w : y = 0 := t _ ((obstruction_kernel (M:=M) (K:=K) P R I y).mpr ⟨x,j,b.symm⟩)
    exact quotient_detects P R z x (b.symm.trans (by rw [w];exact map_zero _))
  intro t y k
  obtain ⟨x,j,a⟩ := (obstruction_kernel (M:=M) P R I y).mp k
  have m := t x j
  subst x
  apply ((h 0).mp j).unique
  · exact a.symm
  · exact (map_zero _).trans (map_zero _).symm
end

section
/-! The double-point test is equivalent to injectivity of the restricted connecting map -/
theorem obstruction_iff_double
    (P₂ : (o.ker^2).IsEffectiveCartier)
    (z : ∀ x : Γ((𝟙_ X.Modules) ⊗ (o.ker^2).sheaf,⊤), x = 0)
    (r : (o.ker^2).comap I.subschemeι = ⊤) :
    Function.Injective (obstructionAt K I P₂ R) ↔ doubleTest I o R.p := by
  let J := o.ker^2
  have f : Scheme.Modules.isFiniteLocallyFree X R.E :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_X₂_of_shortExact R.short
      (Scheme.Modules.isFiniteLocallyFree X).prop_unit ((InvertibleSheaf.toFiniteLocallyFree X).obj M).property
  let G : FiniteLocallyFreeSheaf X := ⟨R.E,f⟩
  have k := actual_native_closed_bundle_section_kernel J G
  rw [marked_injective_iff (K:=K) P₂ R I z]
  constructor
  · intro a s h d
    obtain ⟨x,m,_⟩ := (k s).mp d
    have n : (includeIdeal R.E J).app ⊤ x = s := m
    have w := a x ((mark_off_twist P₂ I r R.p x).mp (by rw [n];exact h))
    exact n.symm.trans ((congrArg ((includeIdeal R.E J).app ⊤) w).trans (map_zero _))
  intro a x h
  let s := (includeIdeal R.E J).app ⊤ x
  have e := (k s).mpr ⟨x,rfl,fun _ v => idealApp_injective J G v⟩
  have w := a s ((mark_off_twist P₂ I r R.p x).mpr h) e
  exact idealApp_injective J G (show (includeIdeal R.E J).app ⊤ x = (includeIdeal R.E J).app ⊤ 0
    from w.trans (map_zero _).symm)
end

section
/-! The source and target of the restricted obstruction both have dimension three -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (p : Spec (.of K) ⟶ X)

theorem three_columns (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (C : I.IsEffectiveCartier) (i : C.toInvertibleSheaf.eulerDegree K = -3)
    (j : P.toInvertibleSheaf.eulerDegree K = -2) :
    finrank K Γ((M.obj ⊗ J.sheaf) ⊗ I.sheaf,⊤) = 3 ∧
      finrank K (Cohomology ((𝟙_ X.Modules) ⊗ J.sheaf) 1) = 3 := by
  let _ := TauCeti.geometricallyConnected_of_section h
  let _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  let _ : RelativeDimensionLE 1 (X ↘ Spec (.of K)) := relativeDimensionLE_of_smoothOfRelativeDimension 1 _
  obtain ⟨m,n⟩ := u
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) := m
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  have hχ := (eulerCharBelow_trivial_eq_one_sub_genus K (s:=o) h).trans
    (congrArg (fun n : ℕ => 1 - (n : ℤ)) n)
  change finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2 at n
  have a (L : InvertibleSheaf X) {H : X.IdealSheafData} (c : H.IsEffectiveCartier) :
      (lineOnTwist L c).eulerDegree K = L.eulerDegree K + c.toInvertibleSheaf.eulerDegree K := by
    rw [← InvertibleSheaf.eulerDegree_tensorProduct]
    unfold InvertibleSheaf.eulerDegree
    rw [eulerCharBelow_congr K (L.tensorProductObjIso c.toInvertibleSheaf) 2]
    rfl
  constructor
  · let L := lineOnTwist (lineOnTwist M P) C
    have t : L.eulerDegree K = 4 := by unfold L;rw [a,a,d,j,i];decide
    have v : 2 * (finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) - 2 <
        L.eulerDegree K := by rw [n,t];decide
    have k := InvertibleSheaf.finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth L v
    rw [n,t,finrank_cohomology_zero_eq_finrank_globalSections] at k
    change finrank K Γ(L.obj,⊤) = 3
    omega
  · have y : Subsingleton Γ((𝟙_ X.Modules) ⊗ J.sheaf,⊤) :=
      (subsingleton_iff_forall_eq 0).mpr (no_negative_sections (K:=K) P (by rw [j];decide))
    rw [InvertibleSheaf.eulerDegree,hχ] at j
    change eulerCharBelow K X J.sheaf 2 - _ = -2 at j
    rw [← eulerCharBelow_congr K (λ_ J.sheaf) 2,eulerCharBelow_two,
      finrank_cohomology_zero_eq_finrank_globalSections,Module.finrank_zero_of_subsingleton] at j
    omega
end

section
/-! The four conditions of (6.3) are equivalent to a single three by three test -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (p : Spec (.of K) ⟶ X)

theorem three_by_three (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (n : o (closedPoint K) ≠ p (closedPoint K)) :
    ∃ H : (o.ker^2).IsEffectiveCartier,
      finrank K Γ((M.obj ⊗ (o.ker^2).sheaf) ⊗ (p.ker^3).sheaf,⊤) = 3 ∧
      finrank K (Cohomology ((𝟙_ X.Modules) ⊗ (o.ker^2).sheaf) 1) = 3 ∧
      ∀ S : LineExtension.Rows M, movingZeroRanks K (p.ker^3) o.ker S.p ↔
        Function.Injective (obstructionAt K (p.ker^3) H S) := by
  let _ := TauCeti.geometricallyConnected_of_section hp
  let _ : RelativeDimensionLE 1 (X ↘ Spec (.of K)) := relativeDimensionLE_of_smoothOfRelativeDimension 1 _
  obtain ⟨C,i⟩ := point_power_degree p hp 3
  obtain ⟨H,j⟩ := point_power_degree o h 2
  obtain ⟨a,b⟩ := three_columns (M:=M) H _ o h u d C i j
  refine ⟨H,a,b,?_⟩
  have z := no_negative_sections (K:=K) H (by rw [j]; decide)
  have k : (o.ker^2).comap (p.ker^3).subschemeι = ⊤ := by
    rw [comap_pow,(separate_third o p hp h n).2.2,← one_eq_top,one_pow]
  intro S
  exact (ranks_iff_double (M:=M) S _ o h d u C i).trans
    (obstruction_iff_double (M:=M) S _ o H z k).symm
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
