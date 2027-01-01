import EPIPaperICommonSymmetricChoosePoleCentre

/-! The moving-zero criterion on every representative and every line in extension space -/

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

section
/-! Moving zero as a property of a class and persistence along every line through a good class -/
open EPI.ActualNormalConnecting
open EPI.ActualNormalConnecting.LineExtension
attribute [local instance] cohomologyBaseModule
variable (E : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) T)
  (u v : M.obj ⟶ T)
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (r : Spec (.of K) ⟶ X)
variable (p : Spec (.of K) ⟶ X)

/-- An extension class admitting a row with (6.3) and a general nowhere-zero section. -/
def movingClass (K : Type u) [Field K] [X.Over (Spec (.of K))] (M : InvertibleSheaf X)
    (I J : X.IdealSheafData) (x : Cohomology M.dual.obj 1) : Prop :=
  ∃ R : LineExtension.Rows M, poleRowClass M R = x ∧ MovingAt K I J R.p

theorem movingClass.line [IsAlgClosed K] [Infinite K]
    (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    {x : Cohomology M.dual.obj 1} (c : movingClass K M (p.ker^3) o.ker x)
    (y : Cohomology M.dual.obj 1) :
    ∀ᶠ t : K in cofinite, movingClass K M (p.ker^3) o.ker (x + t • y) := by
  obtain ⟨S,rfl,k⟩ := c
  obtain ⟨r,H,b,a,w,j,l⟩ :=
    centre_at_pole (M:=M) S _ o h u d k.ranks k.nonempty
  obtain ⟨v,t⟩ := presentation_surjects (M:=M) (poleRow H) a y
  have m : poleRowClass M (poleRow H |>.along v) = y := t
  have n : poleRowClass M S = poleRowClass M ((poleRow H).along b) := (same_iff M _ _).mp w
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (poleRow H).E :=
    (withPole H).property
  filter_upwards [moving_on_line (M:=M) o p (poleRow H) b v h hp u d j l] with s e
  refine ⟨_,?_,e⟩
  exact (value_slide (M:=M) (poleRow H) b v s).trans
    (congrArg₂ (fun a b : Cohomology M.dual.obj 1 => a + s • b) n.symm m)
end

section
/-! The two geometric tests are invariant under quotient-preserving bundle isomorphisms -/
variable (f : W ⟶ V) (q : A ⟶ V) (e : W ≅ A)

omit [X.Over (Spec (.of K))] in
theorem double_transport (w : e.hom ≫ q = f) (h : doubleTest I o f) :
    doubleTest I o q := by
  intro s m t
  have i : e.inv ≫ f = q := by rw [← w,e.inv_hom_id_assoc]
  have u : projectedZero I f (e.inv.app ⊤ s) := by
    unfold projectedZero at *
    let a := I.subschemeι
    rw [I.subschemeι.pullbackSectionsLE_naturality W ⊤ ⊤ a.preimage_top.ge f]
    rw [I.subschemeι.pullbackSectionsLE_naturality A ⊤ ⊤ a.preimage_top.ge q] at m
    exact (congrArg (fun b : A ⟶ V =>
      a.pullbackSectionsLE V ⊤ ⊤ a.preimage_top.ge (b.app ⊤ s)) i).trans m
  apply (ConcreteCategory.bijective_of_isIso (e.inv.app ⊤)).injective
  exact (h _ u (zero_under_map _ e.inv s t)).trans (map_zero _).symm

theorem good_transport (w : e.hom ≫ q = f) (h : containsGood K I J f) :
    containsGood K I J q := by
  obtain ⟨s,n⟩ := h
  have m : (e.hom ▷ J.sheaf).app ⊤ s.val ∈ kernelAt K I J q := by
    rw [mark_on_quotient I q,map_twisted_app f q _ w]
    exact (mark_on_quotient I f _).mp s.property
  refine ⟨⟨_,m⟩,?_⟩
  intro x v
  let a := X.fromSpecResidueField x
  rw [← a.pullbackSectionsLE_top] at v
  have k := zero_under_map a (e.inv ▷ J.sheaf) ((e.hom ▷ J.sheaf).app ⊤ s.val) v
  rw [cancel_twisted_app] at k
  apply n x
  rw [← a.pullbackSectionsLE_top]
  exact k
end

section
/-! A good class has the prescribed moving zero for every representative -/
open EPI.ActualNormalConnecting
open EPI.ActualNormalConnecting.LineExtension
attribute [local instance] cohomologyBaseModule
variable (E : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) T)
  (u v : M.obj ⟶ T)
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (r : Spec (.of K) ⟶ X)
variable (p : Spec (.of K) ⟶ X)

theorem movingClass_iff
    (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9) :
    movingClass K M (p.ker^3) o.ker (poleRowClass M R) ↔
      MovingAt K (p.ker^3) o.ker R.p := by
  refine ⟨?_, fun m => ⟨R,rfl,m⟩⟩
  rintro ⟨S,y,c⟩
  obtain ⟨e,_,w⟩ := (same_iff M S R).mpr y
  let _ := TauCeti.geometricallyConnected_of_section hp
  obtain ⟨C,t⟩ := point_power_degree p hp 3
  have v := (ranks_iff_double (M:=M) S _ o h d u C t).mp c.ranks
  have r := (ranks_iff_double (M:=M) R _ o h d u C t).mpr
    (double_transport _ o S.p R.p e w v)
  have z := good_transport _ S.p R.p e w c.nonempty
  exact ⟨r,z,one_good_suffices (M:=M) R _ o h r z⟩

theorem movingClass_criterion
    (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9) :
    movingClass K M (p.ker^3) o.ker (poleRowClass M R) ↔
      doubleTest (p.ker^3) o R.p ∧ containsGood K (p.ker^3) o.ker R.p := by
  let _ := TauCeti.geometricallyConnected_of_section hp
  obtain ⟨C,t⟩ := point_power_degree p hp 3
  rw [movingClass_iff (M:=M) R _ _ h hp u d,← ranks_iff_double (M:=M) R _ o h d u C t]
  exact ⟨fun c => ⟨c.ranks,c.nonempty⟩,fun ⟨a,b⟩ =>
    ⟨a,b,one_good_suffices (M:=M) R _ o h a b⟩⟩
end

section
/-! The double test, cohomological ranks, non-splitting and the two arrows on every good class -/
open EPI.ActualNormalConnecting
open EPI.ActualNormalConnecting.LineExtension
attribute [local instance] cohomologyBaseModule
variable (E : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) T)
  (u v : M.obj ⟶ T)
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (r : Spec (.of K) ⟶ X)
variable (p : Spec (.of K) ⟶ X)

/-- The numerical and geometric consequences on one representative, without a chosen pole. -/
structure MovingRow (K : Type u) [Field K] [X.Over (Spec (.of K))] (M : InvertibleSheaf X)
    (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
    (R : LineExtension.Rows M) : Prop extends MovingAt K I o.ker R.p where
  double : doubleTest I o R.p
  obstruction : Function.Surjective (EPI.NativeProjectedFixedObstruction.map K I R)
  seven : let _ : Module K Γ(R.E,⊤) := globalSectionsBaseModule K X R.E
          finrank K Γ(R.E,⊤) = 7
  five : finrank K Γ(R.E ⊗ o.ker.sheaf,⊤) = 5
  nonsplit : ¬ ∃ r : M.obj ⟶ R.E, r ≫ R.p = 𝟙 M.obj
  pair : ∀ H : o.ker.IsEffectiveCartier,
    saturatedSections (R.E ⊗ o.ker.sheaf) → twoArrows K H I R.p

theorem movingClass.row
    (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (n : o (closedPoint K) ≠ p (closedPoint K))
    (c : movingClass K M (p.ker^3) o.ker (poleRowClass M R)) :
    MovingRow K M (p.ker^3) o R := by
  let _ := TauCeti.geometricallyConnected_of_section hp
  obtain ⟨C,t⟩ := point_power_degree p hp 3
  have m := (movingClass_iff (M:=M) R o p h hp u d).mp c
  have z := (ranks_iff_double (M:=M) R _ o h d u C t).mp m.ranks
  obtain ⟨a,b,v⟩ := counts_and_nonsplit (M:=M) R _ o h d u C t z
  let _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨_,g⟩ := u
  have k := (sharp_of_double (M:=M) R _ o h z d g C t).2
  obtain ⟨_,i,off⟩ := separate_third o p hp h n
  exact ⟨m,z,k,a,b,v,fun H => arrows_of_moving (K:=K) H _ R.p i off m.ranks m.nonempty⟩
end

section
/-! At general Q each line from a good class works except at finitely many scalars, for all representatives -/
open EPI.ActualNormalConnecting
open EPI.ActualNormalConnecting.LineExtension
attribute [local instance] cohomologyBaseModule
variable (E : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) T)
  (u v : M.obj ⟶ T)
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (r : Spec (.of K) ⟶ X)
variable (p : Spec (.of K) ⟶ X)

/-- Persistence tested on every line, with the desired properties for every representative. -/
def rowsOnLines (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (M : InvertibleSheaf X) (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X) : Prop :=
  (∃ x, movingClass K M I o.ker x) ∧
  ∀ x, movingClass K M I o.ker x → ∀ y : Cohomology M.dual.obj 1,
    ∀ᶠ t : K in cofinite,
      (∃ S : LineExtension.Rows M, poleRowClass M S = x + t • y) ∧
      ∀ S : LineExtension.Rows M, poleRowClass M S = x + t • y → MovingRow K M I o S

theorem general_rows [IsAlgClosed K] [CharZero K]
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9) :
    onCurveOpen K fun q => q (closedPoint K) ∉ p.ker.support ∧ rowsOnLines K M (p.ker^3) q := by
  apply (general_test_point p hp d u).transfer
  rintro q h ⟨_,n,S,s⟩
  have w : q (closedPoint K) ≠ p (closedPoint K) := by
    intro r
    apply n
    rw [r]
    change p (closedPoint K) ∈ (p.ker.support : Set X)
    rw [Scheme.Hom.support_ker]
    exact subset_closure ⟨_,rfl⟩
  refine ⟨n, ⟨_,S,rfl,s.ranks,s.nonempty,s.general⟩,?_⟩
  intro x hx y
  filter_upwards [movingClass.line q p h hp u d hx y] with t c
  have t₀ := c
  obtain ⟨Z,k,_⟩ := t₀
  refine ⟨⟨Z,k⟩,?_⟩
  intro R r
  exact movingClass.row (M:=M) R q p h hp u d w (by rw [r];exact c)
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
