import EPIPaperICommonOverlapOrdersOfPointIdeals
import EPIPaperICommonFastModelSignedCorrections

/-! I, §7.5. Realize a signed point presentation by one frame on the ordinary normalization, using the given four arcs. -/

namespace EPI.FastChain.Overlap
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U O W V : X.Opens} {ι : Type}
variable {P : X.Modules}

section
/-! I, §7.5. A presentation in the Picard group with one ordinary frame for the full set of arcs. -/
open IsLocalRing Coordinate Completion Coarse
open TauCeti.AlgebraicGeometry
open LineBundleClass
variable {K : Type u} [Field K] {F : ι → (Spec (.of (PowerSeries K)) ⟶ X)}
    {A B : LineBundleClass X} {d e : ι → ℤ}

/-- One ordinary frame, with prescribed orders on all arcs at once. -/
def FramedClass (F : ι → (Spec (.of (PowerSeries K)) ⟶ X)) (U : X.Opens)
    (A : LineBundleClass X) (d : ι → ℤ) : Prop :=
  ∃ L : InvertibleSheaf X, mk L = A ∧ ∃ m : LineFrame L.obj U, ∀ j, ArcOrder (F j) m (d j)

theorem FramedClass.on_line (r : FramedClass F U A d) (L : InvertibleSheaf X)
    (a : mk L = A) : ∃ m : LineFrame L.obj U, ∀ j, ArcOrder (F j) m (d j) := by
  obtain ⟨B,b,n,w⟩ := r
  let i := (mk_eq_mk_iff.mp (b.trans a.symm)).some
  exact ⟨n.via i,fun j => (w j).via i⟩

theorem FramedClass.zero
    (g : ∀ j, genericArc (F j) (closedPoint (LaurentSeries K)) ∈ U) :
    FramedClass F U 1 0 :=
  ⟨InvertibleSheaf.trivial X,mk_trivial,_,
    fun j => (ArcOrder.one (g j)).via (InvertibleSheaf.trivialObjIsoUnit X).symm⟩

theorem FramedClass.sub (a : FramedClass F U A d) (b : FramedClass F U B e) :
    FramedClass F U (A⁻¹ * B) (e-d) := by
  obtain ⟨L,rfl,m,r⟩ := a
  obtain ⟨D,rfl,n,s⟩ := b
  let i := homLine (N:=D.obj) L ≪≫ (InvertibleSheaf.tensorProductObjIso L.dual D).symm
  exact ⟨L.dual.tensorProduct D,rfl,(homFrame m n).via i,fun j => ((r j).hom (s j)).via i⟩
end

section
/-! I, §7.5. A frame with divisor minus one at one puncture and zero at all the others. -/
open IsLocalRing Coordinate Completion Coarse
open TauCeti.AlgebraicGeometry
open LineBundleClass
variable {K : Type u} [Field K] {F : ι → (Spec (.of (PowerSeries K)) ⟶ X)}
    {A B : LineBundleClass X} {d e : ι → ℤ}
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open Scheme.IdealSheafData
variable [DecidableEq ι] {p : Spec (.of K) ⟶ X} [IsClosedImmersion p]

theorem outside_point {x : X} (a : x ≠ p (closedPoint K)) :
    x ∈ p.ker.support.compl := by
  change x ∉ (p.ker.support : Set X)
  rw [Scheme.Hom.support_ker,p.isClosedEmbedding.isClosed_range.closure_eq]
  rintro ⟨y,rfl⟩
  exact a (congrArg p (Subsingleton.elim _ _))

theorem FramedClass.ideal (b : p.ker.IsEffectiveCartier) (i : ι)
    (a : ∀ x ∈ U, x ≠ p (closedPoint K))
    (g : ∀ j, genericArc (F j) (closedPoint (LaurentSeries K)) ∈ U)
    (e : center K ≫ F i = p) (t : parameter (F i))
    (other : ∀ j, j ≠ i → F j (closedPoint (PowerSeries K)) ≠ p (closedPoint K)) :
    FramedClass F U (mk (withPole b))⁻¹ (Pi.single i (-1)) := by
  have l : U ≤ p.ker.support.compl := fun x h => outside_point (a x h)
  have x : IsClosed ({p (closedPoint K)} : Set X) := by
    have s : Set.range p = {p (closedPoint K)} := by
      ext y
      constructor
      · rintro ⟨z,rfl⟩
        exact congrArg p (Subsingleton.elim _ _)
      rintro rfl
      exact ⟨_,rfl⟩
    rw [← s]
    exact p.isClosedEmbedding.isClosed_range
  rw [LineCover.withPole_opposite,inv_inv]
  let y := eqToIso b.toInvertibleSheaf_obj.symm
  refine ⟨b.toInvertibleSheaf,rfl,((idealGenerator _).restrict (homOfLE l)).via y,fun j => ?_⟩
  apply ArcOrder.via
  apply ArcOrder.subopen _ _ (g j)
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same]
    exact ArcOrder.ideal e t x b (l (g i))
  rw [Pi.single_eq_of_ne h]
  exact ArcOrder.regular _ (outside_point (other j h))
end

section
/-! I, §7.5. Convert a signed point presentation to the actual open frame, with simultaneous orders. -/
open IsLocalRing Coordinate Completion Coarse
open TauCeti.AlgebraicGeometry
open LineBundleClass
variable {K : Type u} [Field K] {F : ι → (Spec (.of (PowerSeries K)) ⟶ X)}
    {A B : LineBundleClass X} {d e : ι → ℤ}
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open Scheme.IdealSheafData
variable [DecidableEq ι] [Fintype ι]

theorem framed_correction (D : ι → LineBundleClass X)
    (g : ∀ j, genericArc (F j) (closedPoint (LaurentSeries K)) ∈ U)
    (r : ∀ i, FramedClass F U (D i)⁻¹ (Pi.single i (-1))) (d : ι → ℤ) :
    FramedClass F U (correction D d) d := by
  refine signed_induction (fun e => FramedClass F U (correction D e) e) ?_ ?_ ?_ d
  · have h : correction D 0 = 1 := by simp [correction]
    rw [h]
    exact FramedClass.zero g
  · intro i
    have h : correction D (Pi.single i (-1)) = (D i)⁻¹ := by
      unfold correction
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ w; simp [Pi.single_eq_of_ne w]
      · simp
    rw [h]
    exact r i
  intro m n a b
  have h : correction D (n-m) = (correction D m)⁻¹ * correction D n := by
    simp only [correction,Pi.sub_apply,zpow_sub,Finset.prod_mul_distrib,
      Finset.prod_inv_distrib]
    exact mul_comm _ _
  rw [h]
  exact a.sub b

theorem framed_points (q : ι → (Spec (.of K) ⟶ X)) [∀ i, IsClosedImmersion (q i)]
    (c : ∀ i, (q i).ker.IsEffectiveCartier) (a : ∀ x ∈ U, ∀ i, x ≠ q i (closedPoint K))
    (s : ∀ i j, i ≠ j → q i (closedPoint K) ≠ q j (closedPoint K))
    (g : ∀ j, genericArc (F j) (closedPoint (LaurentSeries K)) ∈ U)
    (v : ∀ j, center K ≫ F j = q j) (t : ∀ j, parameter (F j))
    (L : InvertibleSheaf X)
    (h : mk L = correction (fun i => mk (withPole (c i))) d) :
    ∃ m : LineFrame L.obj U, ∀ j, ArcOrder (F j) m (d j) := by
  refine (framed_correction (fun i => mk (withPole (c i))) g (fun i =>
    FramedClass.ideal (c i) i (fun x b => a x b i) g (v i) (t i) ?_) d).on_line L h
  intro j w
  rw [arc_point (v j)]
  exact s j i w
end

section
/-! I, §7.5. The marked reciprocal chart gives one actual frame with the four prescribed orders. -/
open IsLocalRing Coordinate Completion
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] {Z : Scheme.{u}} {ρ : X ⟶ Spec (.of K)}
    {p : Spec (.of K) ⟶ X} {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}
    (A : Reciprocal D)

def arcs : Fin 4 → (Spec (.of (PowerSeries K)) ⟶ X) :=
  Fin.snoc A.branch A.lastBranch

theorem arcs_first (i : Fin 3) : arcs A i.castSucc = A.branch i := Fin.snoc_castSucc _ _ _

theorem arcs_last : arcs A 3 = A.lastBranch := Fin.snoc_last _ _

theorem arcs_center (j : Fin 4) : center K ≫ arcs A j = D.q j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact (congrArg (center K ≫ ·) (arcs_last A)).trans A.at_last
  rw [arcs_first,A.at_branch]

theorem arcs_parameter (j : Fin 4) : parameter (arcs A j) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change parameter (arcs A 3)
    rw [arcs_last]
    exact A.lastParameter
  rw [arcs_first]
  exact A.parameter i

theorem arcs_ordinary (j : Fin 4) :
    genericArc (arcs A j) (closedPoint (LaurentSeries K)) ∈ D.ν ⁻¹ᵁ D.O := by
  change genericArc (arcs A j ≫ D.ν) (closedPoint (LaurentSeries K)) ∈ D.O
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change genericArc (arcs A 3 ≫ D.ν) _ ∈ D.O
    rw [arcs_last]
    exact (A.on_generic (reciprocal_relation K).other A.last_generic).choose
  rw [arcs_first]
  exact (A.on_generic (taylor_inj _) (A.branch_generic i)).choose

theorem normalization_frame [IsSeparated ρ] (L : InvertibleSheaf X)
    (c : ∀ i, (D.q i).ker.IsEffectiveCartier) {d : Fin 4 → ℤ}
    (h : LineBundleClass.mk L = correction (fun i => LineBundleClass.mk (withPole (c i))) d) :
    ∃ m : LineFrame L.obj (D.ν ⁻¹ᵁ D.O), ∀ j, ArcOrder (arcs A j) m (d j) := by
  have : ∀ i, IsClosedImmersion (D.q i) :=
    fun i => (D.q i).isClosedImmersion_of_comp_eq_id (D.rational i)
  exact framed_points D.q c (fun x => (D.ends x).mp) D.separate
    (arcs_ordinary A) (arcs_center A) (arcs_parameter A) L h
end

end
end EPI.FastChain.Overlap
