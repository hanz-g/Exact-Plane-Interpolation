import EPIPaperICommonFastModelTreeFrames
import TauCeti.AlgebraicGeometry.IdealSheaf.GenericPoint

/-! I, §7.2. A line bundle trivial on each component of a rational tree is trivial on the tree. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open Scheme.Modules CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open EPI.NativeBinaryClosedUnionHOne
variable {X Y Z C S : Scheme.{u}} {I J : X.IdealSheafData}
open TauCeti (tensorPow)
open CategoryTheory.Functor MonoidalCategory
variable (j : Y ⟶ X) {M N : X.Modules} {L : InvertibleSheaf X}

section
/-! I, §7.2. Preserve the rational attaching point inside the total curve. -/
variable (v : Y ⟶ X) [IsClosedImmersion v]

theorem same_closed_scheme (D : X.IdealSheafData) (p : v.ker ≤ D) :
    ((D.comap v).subschemeι ≫ v).ker = D := by
  rw [Scheme.Hom.ker_comp,ker_subschemeι,map_comap_of_isClosedImmersion,
    sup_eq_left.mpr p]

theorem rational_section [X.Over (Spec (.of K))] (L : RationalLine K J)
    (e : Junction K I J) :
    IsIso ((I ⊔ J).subschemeι ≫ X ↘ Spec (.of K)) := by
  obtain ⟨E,hE⟩ := L
  obtain ⟨q,hq,c,hc⟩ := e
  let p := J.subschemeι ≫ X ↘ Spec (.of K)
  have : IsSeparated p := by unfold p;rw [← hE];infer_instance
  have := q.isClosedImmersion_of_comp_eq_id (f:=p) hq
  have := q.isIso_ker_subschemeι_comp (f:=p) hq
  have a : (I ⊔ J).subschemeι ≫ X ↘ Spec (.of K) = c.hom ≫ q.ker.subschemeι ≫ p := by
    rw [← Category.assoc,hc]
    unfold p
    rw [← Category.assoc,inclusion_subschemeι]
  rw [a]
  infer_instance

theorem same_point (D : X.IdealSheafData) (p : v.ker ≤ D) (π : X ⟶ S)
    [IsIso (D.subschemeι ≫ π)] : IsIso ((D.comap v).subschemeι ≫ v ≫ π) := by
  let c := (D.comap v).subschemeι ≫ v
  have h : D.subschemeι.ker = c.ker := (ker_subschemeι _).trans (same_closed_scheme v D p).symm
  have := IsClosedImmersion.isIso_lift _ _ h
  rw [← Category.assoc]
  change IsIso (c ≫ π)
  rw [← IsClosedImmersion.lift_fac D.subschemeι c h.le,Category.assoc]
  infer_instance
end

section
/-! I, §7.2. Triviality on a schematic union with one rational attachment. -/
variable (v : Y ⟶ X) [IsClosedImmersion v]
variable [X.Over (Spec (.of K))]

def OnPart (v : Y ⟶ X) (T : LineBundleClass Y) (D : X.IdealSheafData) : Prop :=
  LineBundleClass.pullback (D.comap v).subschemeι T = 1

omit [X.Over (Spec (.of K))] [IsClosedImmersion v] in
theorem OnPart.restrict {v : Y ⟶ X} {T : LineBundleClass Y} (h : OnPart v T I) (u : I ≤ J) :
    OnPart v T J := by
  unfold OnPart at *
  rw [← inclusion_subschemeι (comap_mono v u),← LineBundleClass.pullback_comp,h,
    LineBundleClass.pullback_one]

theorem join_parts {T : LineBundleClass Y} (l : v.ker ≤ I ⊓ J)
    (a : OnPart v T I) (b : OnPart v T J)
    (c : I ⊔ J = ⊤ ∨ IsIso ((I ⊔ J).subschemeι ≫ X ↘ Spec (.of K))) :
    OnPart v T (I ⊓ J) := by
  unfold OnPart
  rw [same_intersection v I J (l.trans inf_le_left) (l.trans inf_le_right)]
  apply glue_frames T a b
  rcases c with c|c
  · left
    rw [← comap_sup,c,comap_top]
  right
  let D := I.comap v ⊔ J.comap v
  let π := v ≫ X ↘ Spec (.of K)
  have : IsIso (D.subschemeι ≫ π) := by
    unfold D
    rw [← comap_sup]
    exact same_point v _ (le_trans (l.trans inf_le_left) le_sup_left) _
  refine ⟨(J.comap v).subschemeι ≫ π ≫ inv (D.subschemeι ≫ π),?_⟩
  rw [← Category.assoc,inclusion_subschemeι,← Category.assoc,IsIso.hom_inv_id]
end

section
/-! I, §7.2. Triviality on each component implies triviality on a rational tree. -/
variable (v : Y ⟶ X) [IsClosedImmersion v]
variable [X.Over (Spec (.of K))]

/-- Triviality on the components suffices on a rational tree.  The ambient
scheme and the scheme carrying the line bundle need not coincide. -/
theorem Tree.frames (t : Tree K I) (T : LineBundleClass Y) (l : v.ker ≤ I)
    (h : ∀ P, I ≤ P → RationalLine K P → OnPart v T P) : OnPart v T I := by
  induction t with
  | first a => exact h _ le_rfl a
  | grow _ b e ih =>
    apply join_parts v (K:=K) l _ (h _ inf_le_right b) (Or.inr (rational_section b e))
    exact ih (l.trans inf_le_left) (fun P p => h P (le_trans inf_le_left p))

omit [X.Over (Spec (.of K))] in
theorem integral_split {P : X.IdealSheafData} [IsIntegral P.subscheme]
    (a : I ⊓ J ≤ P) : I ≤ P ∨ J ≤ P := by
  let q := P.subschemeι (genericPoint P.subscheme)
  have z : q ∈ (P.support : Set X) := by
    rw [← P.range_subschemeι];exact Set.mem_range_self _
  have mem : q ∈ (I.support : Set X) ∨ q ∈ (J.support : Set X) :=
    support_antitone ((show I * J ≤ I ⊓ J from fun _ => Ideal.mul_le_inf).trans a) z
  have r (D : X.IdealSheafData) (u : q ∈ (D.support : Set X)) : D ≤ P := by
    apply le_trans _ P.vanishingIdeal_closure_subschemeι_genericPoint.le
    apply le_support_iff_le_vanishingIdeal.mp
    exact closure_minimal (Set.singleton_subset_iff.mpr u) D.support.isClosed
  exact mem.imp (r I) (r J)

omit [X.Over (Spec (.of K))] in
theorem integral_in_path {P : X.IdealSheafData} [IsIntegral P.subscheme]
    {f : ℕ → X.IdealSheafData} {n : ℕ} (a : path f n ≤ P) : ∃ i ≤ n, f i ≤ P := by
  induction n with
  | zero => exact ⟨0,le_rfl,a⟩
  | succ n ih =>
    rcases integral_split (I:=path f n) (J:=f (n+1)) a with h|h
    · obtain ⟨i,t,p⟩ := ih h
      exact ⟨i,by omega,p⟩
    exact ⟨_,le_rfl,h⟩
end

section
/-! I, §7.2. Restriction to an embedded rational path and all its parametrizations. -/
variable (v : Y ⟶ X) [IsClosedImmersion v]
variable [X.Over (Spec (.of K))]

theorem frame_path (T : LineBundleClass Y) (f : ℕ → X.IdealSheafData) (n : ℕ)
    (t : Tree K (path f n)) (l : v.ker ≤ path f n)
    (h : ∀ i ≤ n, OnPart v T (f i)) : OnPart v T (path f n) := by
  refine t.frames v T l ?_
  rintro P u ⟨E,_⟩
  have : IsIntegral P.subscheme := IsIntegral.of_isIso E.inv
  obtain ⟨i,hi,e⟩ := integral_in_path u
  exact (h i hi).restrict e

omit [X.Over (Spec (.of K))] in
theorem OnPart.pull {v : Y ⟶ X} [IsClosedImmersion v] {T : LineBundleClass Y}
    (h : OnPart v T I) (i : Z ⟶ Y) (p : I ≤ (i ≫ v).ker) :
    LineBundleClass.pullback i T = 1 := by
  have w : (I.comap v).subschemeι.ker ≤ i.ker := by
    rw [ker_subschemeι,← Scheme.Hom.comap_ker_comp_of_isClosedImmersion i v]
    exact comap_mono v p
  unfold OnPart at h
  rw [← IsClosedImmersion.lift_fac _ _ w,← LineBundleClass.pullback_comp,h,
    LineBundleClass.pullback_one]
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
