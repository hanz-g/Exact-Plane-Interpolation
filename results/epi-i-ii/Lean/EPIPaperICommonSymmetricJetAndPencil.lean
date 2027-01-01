import EPIPaperICommonSymmetricMatchedToArrows
import EPINativeProjectedKernelDoublePointBijective
import EPINativeDegreeNineThreePQuotientLineEval
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
import EPINativeChosenMatchedPoleRow
import EPINativeMatchedPoleFirstOrder

/-! One vanishing test controls both the obstruction and an actual marked pencil -/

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
open EPI.NativeProjectedClosedJet EPI.NativeProjectedFixedObstruction
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]

section
/-! Dimension comparison at a double point on any marked row -/
def restrictSections [Y.Over (Spec (.of K))] [g.IsOver (Spec (.of K))] (T : X.Modules) :
    Γ(T,⊤) →ₗ[K] Γ((Scheme.Modules.pullback g).obj T,⊤) where
  toFun := g.pullbackSectionsLE T ⊤ ⊤ g.preimage_top.ge
  map_add' := map_add _
  map_smul' := by
    intro r s
    change g.pullbackSectionsLE T ⊤ ⊤ g.preimage_top.ge (baseRingToGlobalSections K X r • s) =
      baseRingToGlobalSections K Y r • g.pullbackSectionsLE T ⊤ ⊤ g.preimage_top.ge s
    rw [map_smulₛₗ]
    have e : g.appLE ⊤ ⊤ g.preimage_top.ge = g.appTop := g.appLE_eq_app
    exact congrArg (fun c : Γ(Y,⊤) => c • _) ((congrArg (fun f : Γ(X,⊤) ⟶ Γ(Y,⊤) =>
      f.hom (baseRingToGlobalSections K X r)) e).trans (g.appTop_baseRingToGlobalSections (R:=K) r))

abbrev doubleTest {V W : X.Modules} (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
    (p : V ⟶ W) : Prop :=
  ∀ t : Γ(V,⊤), projectedZero I p t →
    (o.ker^2).subschemeι.pullbackSectionsLE V ⊤ ⊤ (o.ker^2).subschemeι.preimage_top.ge t = 0 → t = 0

theorem jet_ceiling (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _) (a : doubleTest I o R.p)
    : let _ : Module K Γ(R.E,⊤) := globalSectionsBaseModule K X R.E
      ∀ B : Submodule K Γ(R.E,⊤), (∀ t, t ∈ B ↔ projectedZero I R.p t) → finrank K B ≤ 4 := by
  intro _ B b
  let D := o.ker^2
  let _ : D.subscheme.Over (Spec (.of K)) := ⟨D.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : D.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have ⟨m,d⟩ := actual_native_spatial_point_power_row_section_rank K M R o h 2 (by decide)
  let _ : Module.Finite K Γ((Scheme.Modules.pullback D.subschemeι).obj R.E,⊤) := m
  let j := (restrictSections (K:=K) D.subschemeι R.E).comp B.subtype
  have u : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).mpr ?_
    intro t ht
    exact Subtype.ext (a t.val ((b t.val).mp t.property) ht)
  exact (LinearMap.finrank_le_finrank_of_injective u).trans_eq d
end

section
/-! A single vanishing test forces surjective obstruction and dimension four -/
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
variable [GeometricallyConnected (X ↘ Spec (.of K))] [GeometricallyIntegral (X ↘ Spec (.of K))]

private theorem onto_two {U V : Type u} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (q : U →ₗ[K] V) (h : finrank K V = 2) (d : 4 + finrank K q.range = 6) :
    Function.Surjective q := by
  let _ : Module.Finite K V := Module.finite_of_finrank_pos (by rw [h]; decide)
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))

theorem sharp_of_double (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _) (a : doubleTest I o R.p)
    (e : M.eulerDegree K = 9) (u : finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2)
    (D : I.IsEffectiveCartier) (t : D.toInvertibleSheaf.eulerDegree K = -3) :
    FourData K R.E M.obj I R.p ∧ Function.Surjective (EPI.NativeProjectedFixedObstruction.map K I R) := by
  let U : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let _ : Module K (Cohomology U 0) := Scheme.Modules.cohomologyBaseModule K X U 0
  let _ : Module K (Cohomology U 1) := Scheme.Modules.cohomologyBaseModule K X U 1
  have h₀ : finrank K Γ(U,⊤) = 1 := by
    have e := (trivialCohomologyBaseLinearEquiv K X 0).finrank_eq.trans
      (cohomologyZeroBaseLinearEquiv K X U).finrank_eq
    exact e.symm.trans (finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral K)
  have h₁ := (trivialCohomologyBaseLinearEquiv K X 1).finrank_eq.symm.trans u
  obtain ⟨_,m,w,_⟩ := SectionCurve.actual_degree_nine_threeP_quotient_line_eval K M e u I D t
  have z := actual_native_projected_closed_jet K U R.E M I R.i R.p R.w R.short
  have k := actual_native_projected_closed_jet_rank K U R.E M I R.i R.p R.w R.short z h₀ h₁ m w
  obtain ⟨A,p,q,b,d,_,l,_⟩ := k
  have c := (jet_ceiling (M:=M) R I o h a A b).antisymm l
  exact ⟨⟨A,p,q,b,c⟩,onto_two (EPI.NativeProjectedFixedObstruction.map K I R) h₁ (c ▸ d)⟩
end

section
/-! One kernel vanishing test and one nowhere-vanishing matched lift give a transverse pair -/
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
variable [GeometricallyConnected (X ↘ Spec (.of K))] [GeometricallyIntegral (X ↘ Spec (.of K))]

def matchedMember (M : InvertibleSheaf X)
    (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
    (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X) : Prop :=
  ∃ (L : X.Modules) (f : R.E ⟶ L) (l : Γ(L,⊤)) (y : Γ(M.obj ⊗ I.sheaf,⊤)),
    MatchedPoleFirstOrderData K M R I o L f l y

theorem arrows_of_double (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _) (a : doubleTest I o R.p)
    (e : M.eulerDegree K = 9) (u : finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2)
    (D : I.IsEffectiveCartier) (t : D.toInvertibleSheaf.eulerDegree K = -3)
    (k : matchedMember M R I o)
    (r : J = o.ker ^ 1) {x : X} (hx : x ∈ J.support)
    (s : J.comap I.subschemeι = ⊤)
    (g : saturatedSections (R.E ⊗ J.sheaf)) : twoArrows K P I R.p := by
  obtain ⟨d,_⟩ := sharp_of_double (M:=M) R I o h a e u D t
  obtain ⟨B,_,m,b,f,_,_,j⟩ := actual_native_projected_kernel_double_point_bijective K M R I o h d a
  obtain ⟨L,ρ,l,y,k⟩ := k
  exact matched_to_arrows (M:=M) P R I o r hx s B f j b k g

omit [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [GeometricallyConnected (X ↘ Spec (.of K))]
  [GeometricallyIntegral (X ↘ Spec (.of K))] in
theorem test_of_bijective :
    let _ : Module K Γ(R.E,⊤) := globalSectionsBaseModule K X R.E
    ∀ B : Submodule K Γ(R.E,⊤), (∀ t, t ∈ B ↔ projectedZero I R.p t) →
    Function.Bijective (fun t : B => (o.ker^2).subschemeι.pullbackSectionsLE R.E ⊤ ⊤
      (o.ker^2).subschemeι.preimage_top.ge t.val) → doubleTest I o R.p := by
  intro _ B b d t p j
  let a : B := ⟨t,(b _).mpr p⟩
  have z : a = 0 := d.1 (j.trans (map_zero _).symm)
  exact congrArg Subtype.val z
end

section
/-! Existence of an actual pole, row, projected kernel test and matched section on the same curve -/
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
variable [GeometricallyConnected (X ↘ Spec (.of K))]
open EPI.NativeChosenMatchedPoleRow
variable [CharZero K] [IsAlgClosed K]
  (p : Spec (.of K) ⟶ X)

theorem exists_matched_test (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (e : M.eulerDegree K = 9) (u : finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2)
    (D : (p.ker^3).IsEffectiveCartier) (t : D.toInvertibleSheaf.eulerDegree K = -3) :
    ∃ q : Spec (.of K) ⟶ X, q ≫ (X ↘ Spec (.of K)) = 𝟙 _ ∧
      q (closedPoint K) ≠ p (closedPoint K) ∧
      ∃ T : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj,
        doubleTest (p.ker^3) q T.p ∧ matchedMember M T (p.ker^3) q := by
  obtain ⟨q₀,hq₀,_,_,E,_,_,q,hq,n,h,_,_,l,_,l₁,l₂,_,_,_,_,y,_,m,c,_,θ,j,
    a,w,S,_,B,_,_,b,_,_,_,d⟩ := (actual_native_chosen_matched_pole_row K p hp u M e D t).data
  have f := actual_native_matched_pole_first_order K q₀ q hq₀ hq h M (p.ker^3) E a w S θ
    l y l₁ l₂ m c j
  refine ⟨q,hq,n,_,?_,_,_,l,y,f⟩
  exact test_of_bijective (M:=M) _ _ q B b d
end

section
/-! Produce the vanishing test, surjectivity and two directions on one actual extension -/
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
variable [GeometricallyConnected (X ↘ Spec (.of K))]
open EPI.NativeChosenMatchedPoleRow
variable [CharZero K] [IsAlgClosed K]
  (p : Spec (.of K) ⟶ X)

theorem exists_good_pencil (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (e : M.eulerDegree K = 9) (u : finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2)
    (D : (p.ker^3).IsEffectiveCartier) (t : D.toInvertibleSheaf.eulerDegree K = -3) :
    ∃ q : Spec (.of K) ⟶ X, q ≫ (X ↘ Spec (.of K)) = 𝟙 _ ∧
      q (closedPoint K) ≠ p (closedPoint K) ∧
      ∃ (H : q.ker.IsEffectiveCartier)
        (T : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj),
        Function.Surjective (EPI.NativeProjectedFixedObstruction.map K (p.ker^3) T) ∧
        doubleTest (p.ker^3) q T.p ∧ matchedMember M T (p.ker^3) q ∧
        (saturatedSections (T.E ⊗ q.ker.sheaf) → twoArrows K H (p.ker^3) T.p) := by
  obtain ⟨q,hq,n,T,a,b⟩ := exists_matched_test (M:=M) p hp e u D t
  have H := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (s:=q) (f:=X ↘ Spec (.of K)) (hs:=hq)).isEffectiveCartier
  have supp (x : Spec (.of K) ⟶ X) (r : x ≫ (X ↘ Spec (.of K)) = 𝟙 _) :
      (x.ker.support : Set X) = {x (closedPoint K)} := by
    let _ : IsClosedImmersion x := x.isClosedImmersion_of_comp_eq_id r
    rw [Scheme.Hom.support_ker,x.isClosedEmbedding.isClosed_range.closure_eq]
    exact Set.range_eq_singleton (fun i => congrArg x (Subsingleton.elim i (closedPoint K)))
  have off : q.ker.comap (p.ker^3).subschemeι = ⊤ := by
    apply (comap_eq_top_iff _ _).mpr
    apply top_unique
    intro x _ c
    have z : (p.ker^3).subschemeι x ∈ ((p.ker^3).support : Set X) := (p.ker^3).range_subschemeι.subset ⟨x,rfl⟩
    rw [support_pow _ 3 (by decide),supp p hp, Set.mem_singleton_iff] at z
    have y : (p.ker^3).subschemeι x ∈ (q.ker.support : Set X) := c
    rw [supp q hq,Set.mem_singleton_iff] at y
    exact n (y.symm.trans z)
  have i : q (closedPoint K) ∈ (q.ker.support : Set X) := by rw [supp q hq]; exact rfl
  let _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have r := sharp_of_double (M:=M) T _ q hq a e u D t
  exact ⟨q,hq,n,H,T,r.2,a,b,arrows_of_double (M:=M) H T _ q hq a e u D t b
    (pow_one _).symm i off⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
