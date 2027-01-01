import EPIPaperICommonCoarseDiagonalComparison

/-! I, §7.5. Compare frames on punctured arcs, independently of a regular local frame. Transport, Hom and products. -/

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
/-! I, §7.5. The ratio of two arbitrary line generators specializes coherently on every smaller overlap. -/
variable (m : LineFrame M U) (n : LineFrame M V) (k : W ≤ U) (l : W ≤ V)

def factorOn : Γ(X,W) :=
  (n.restrict (homOfLE l)).synthesis.symm (gen m k)

theorem factorOn_spec : gen m k = factorOn m n k l • gen n l :=
  ((n.restrict (homOfLE l)).synthesis.apply_symm_apply (gen m k)).symm

theorem factorOn_eq {r : Γ(X,W)} (h : gen m k = r • gen n l) : factorOn m n k l = r :=
  (n.frame W (homOfLE l)).injective ((factorOn_spec m n k l).symm.trans h)

theorem factorOn_self : factorOn m m k k = 1 :=
  factorOn_eq _ _ _ _ (one_smul _ _).symm

theorem factorOn_mul (p : LineFrame M O) (i : W ≤ O) :
    factorOn m p k i = factorOn m n k l * factorOn n p l i := by
  apply factorOn_eq
  rw [mul_smul,← factorOn_spec,← factorOn_spec]

theorem factorOn_unit : IsUnit (factorOn m n k l) := by
  apply isUnit_iff_exists_inv.mpr
  exact ⟨factorOn n m l k,by rw [← factorOn_mul,factorOn_self]⟩

theorem factorOn_res {D : X.Opens} (a : D ≤ W) :
    res a (factorOn m n k l) = factorOn m n (a.trans k) (a.trans l) := by
  symm
  apply factorOn_eq
  exact (gen_shrink m k (homOfLE a)).symm.trans
    ((congrArg (shrink M (homOfLE a)) (factorOn_spec m n k l)).trans
      (gen_scale n l (homOfLE a) _))
end

section
/-! I, §7.5. Evaluation at a single field-valued point is independent of the open used to Completion.read the transition. -/
open IsLocalRing Coordinate Completion
variable {K : Type u} [Field K] {L : Type u} [Field L]
variable (y : Spec (.of L) ⟶ X) (m : LineFrame M U) (n : LineFrame M V)
   (u : y (closedPoint L) ∈ U) (v : y (closedPoint L) ∈ V)

def ratioAt (u : y (closedPoint L) ∈ U) (v : y (closedPoint L) ∈ V) : L :=
  Completion.read (V:=U ⊓ V) y ⟨u,v⟩ (factorOn m n inf_le_left inf_le_right)

theorem ratioAt_on (u : y (closedPoint L) ∈ U) (v : y (closedPoint L) ∈ V)
    (a : W ≤ U) (b : W ≤ V) (c : y (closedPoint L) ∈ W) :
    ratioAt y m n u v = Completion.read y c (factorOn m n a b) := by
  let i : W ⟶ U ⊓ V := homOfLE (le_inf a b)
  refine (Coordinate.read_res i c (factorOn m n inf_le_left inf_le_right)).symm.trans ?_
  exact congrArg (Completion.read y c) (factorOn_res m n inf_le_left inf_le_right i.le)

theorem ratioAt_eq (u : y (closedPoint L) ∈ U) (v : y (closedPoint L) ∈ V)
    (a : W ≤ U) (b : W ≤ V) (c : y (closedPoint L) ∈ W)
    {r : Γ(X,W)} (e : gen m a = r • gen n b) :
    ratioAt y m n u v = Completion.read y c r := by
  rw [ratioAt_on y m n u v a b c,factorOn_eq _ _ _ _ e]

theorem ratioAt_mul (p : LineFrame M O) (u : y (closedPoint L) ∈ U)
    (v : y (closedPoint L) ∈ V) (o : y (closedPoint L) ∈ O) :
    ratioAt y m p u o = ratioAt y m n u v * ratioAt y n p v o := by
  have x : y (closedPoint L) ∈ U ⊓ V ⊓ O := ⟨⟨u,v⟩,o⟩
  have a : U ⊓ V ⊓ O ≤ U := inf_le_left.trans inf_le_left
  have b : U ⊓ V ⊓ O ≤ V := inf_le_left.trans inf_le_right
  have c : U ⊓ V ⊓ O ≤ O := inf_le_right
  rw [ratioAt_on y _ _ u o a c x,ratioAt_on y _ _ u v a b x,ratioAt_on y _ _ v o b c x,
    factorOn_mul m n a b p c,map_mul]
end

section
/-! I, §7.5. Orders relative to an arbitrary regular frame at the centre of the arc. -/
open IsLocalRing Coordinate Completion EPI.Incidence.Coble.TwistedNode Pole Coarse
variable {K : Type u} [Field K] (f : Spec (.of (PowerSeries K)) ⟶ X)
variable (m : LineFrame M U) (n : LineFrame M V) {d e : ℤ}

theorem generic_in (u : f (closedPoint (PowerSeries K)) ∈ U) :
    genericArc f (closedPoint (LaurentSeries K)) ∈ U :=
  Completion.inside f u (x:=Spec.map (CommRingCat.ofHom (seriesIn K))
    (closedPoint (LaurentSeries K))) True.intro

theorem ratioAt_unit (u : f (closedPoint (PowerSeries K)) ∈ U)
    (v : f (closedPoint (PowerSeries K)) ∈ V) :
    HasOrder (ratioAt (genericArc f) m n (generic_in f u) (generic_in f v)) 0 := by
  have a : f (closedPoint (PowerSeries K)) ∈ U ⊓ V := ⟨u,v⟩
  rw [ratioAt_on _ _ _ _ _ inf_le_left inf_le_right (generic_in f a)]
  erw [Completion.read_base f (seriesIn K) a (generic_in f a)]
  exact HasOrder.unit ((factorOn_unit m n _ _).map _)

/-- Order of a frame along a punctured formal arc, relative to any
regular generator through its centre. -/
def ArcOrder (d : ℤ) : Prop :=
  ∃ (u : genericArc f (closedPoint (LaurentSeries K)) ∈ U) (V : X.Opens)
    (v : f (closedPoint (PowerSeries K)) ∈ V) (n : LineFrame M V),
    HasOrder (ratioAt (genericArc f) m n u (generic_in f v)) d

variable {f m n}
theorem ArcOrder.compare (r : ArcOrder f m d) (n : LineFrame M V)
    (u : genericArc f (closedPoint (LaurentSeries K)) ∈ U)
    (v : f (closedPoint (PowerSeries K)) ∈ V) :
    HasOrder (ratioAt (genericArc f) m n u (generic_in f v)) d := by
  obtain ⟨_,W,w,p,b⟩ := r
  rw [ratioAt_mul _ _ p _ _ (generic_in f w)]
  simpa only [add_zero] using b.mul (ratioAt_unit f p n w v)

theorem ArcOrder.regular (m : LineFrame M U) (u : f (closedPoint (PowerSeries K)) ∈ U) :
    ArcOrder f m 0 :=
  ⟨generic_in f u,U,u,m,ratioAt_unit f m m u u⟩
end

section
/-! I, §7.5. Independence of the punctured open and transport of orders along isomorphisms. -/
open IsLocalRing Coordinate Completion EPI.Incidence.Coble.TwistedNode Pole Coarse
variable {K : Type u} [Field K] {f : Spec (.of (PowerSeries K)) ⟶ X}
variable {m : LineFrame M U} {n : LineFrame M V} {d e : ℤ}

theorem gen_twice (a : V ≤ U) (b : W ≤ V) :
    gen (m.restrict (homOfLE a)) b = gen m (b.trans a) :=
  nested M m.section₀ (homOfLE a) (homOfLE b) (homOfLE (b.trans a))

theorem ArcOrder.subopen (r : ArcOrder f m d) (a : V ≤ U)
    (v : genericArc f (closedPoint (LaurentSeries K)) ∈ V) :
    ArcOrder f (m.restrict (homOfLE a)) d := by
  obtain ⟨u,O,o,p,t⟩ := r
  refine ⟨v,O,o,p,?_⟩
  have k : V ⊓ O ≤ V := inf_le_left
  have l : V ⊓ O ≤ O := inf_le_right
  have c : genericArc f (closedPoint (LaurentSeries K)) ∈ V ⊓ O := ⟨v,generic_in f o⟩
  rw [ratioAt_on _ _ _ _ _ (k.trans a) l c] at t
  rw [ratioAt_eq _ _ _ _ _ k l c ((gen_twice a k).trans (factorOn_spec m p _ l))]
  exact t

theorem gen_via (t : M ≅ N) (a : W ≤ U) : gen (m.via t) a = t.hom.app W (gen m a) :=
  (Hom.naturality_apply t.hom (homOfLE a) m.section₀).symm

theorem ArcOrder.via (r : ArcOrder f m d) (t : M ≅ N) : ArcOrder f (m.via t) d := by
  obtain ⟨u,V,v,n,h⟩ := r
  refine ⟨u,V,v,n.via t,?_⟩
  have k : U ⊓ V ≤ U := inf_le_left
  have l : U ⊓ V ≤ V := inf_le_right
  have c : genericArc f (closedPoint (LaurentSeries K)) ∈ U ⊓ V := ⟨u,generic_in f v⟩
  rw [ratioAt_on _ _ _ _ _ k l c] at h
  have e : gen (m.via t) k = factorOn m n k l • gen (n.via t) l := by
    rw [gen_via,gen_via,factorOn_spec m n k l]
    exact (((sectionsFunctor (U ⊓ V)).mapIso t).toLinearEquiv).map_smul _ _
  rw [ratioAt_eq _ _ _ _ _ k l c e]
  exact h

theorem ArcOrder.one (u : genericArc f (closedPoint (LaurentSeries K)) ∈ U) :
    ArcOrder f (unitFrame U) 0 := by
  have v : f (closedPoint (PowerSeries K)) ∈ (⊤ : X.Opens) := True.intro
  have e : (unitFrame (⊤ : X.Opens)).restrict (homOfLE (le_top : U ≤ ⊤)) = unitFrame U :=
    line_eq (map_one (X.presheaf.map (homOfLE le_top).op).hom)
  rw [← e]
  exact (ArcOrder.regular _ v).subopen _ u
end

section
/-! I, §7.5. Signed orders of the actual Hom, dual and product frames. -/
open IsLocalRing Coordinate Completion EPI.Incidence.Coble.TwistedNode Pole Coarse
variable {K : Type u} [Field K] {f : Spec (.of (PowerSeries K)) ⟶ X}
variable {m : LineFrame M U} {n : LineFrame M V} {d e : ℤ}
variable {p : LineFrame N U} {q : LineFrame N V}

theorem ratioAt_hom {L : Type u} [Field L] (y : Spec (.of L) ⟶ X)
    (u : y (closedPoint L) ∈ U) (v : y (closedPoint L) ∈ V) :
    ratioAt y (homFrame m p) (homFrame n q) u v * ratioAt y m n u v =
      ratioAt y p q u v := by
  have a : U ⊓ V ≤ U := inf_le_left
  have b : U ⊓ V ≤ V := inf_le_right
  have e := factorOn_spec (homFrame m p) (homFrame n q) a b
  unfold gen at e
  rw [homFrame_restrict,homFrame_restrict] at e
  unfold ratioAt
  rw [← map_mul]
  exact congrArg _ (hom_cross (factorOn_spec m n a b) (factorOn_spec p q a b) e)

theorem ArcOrder.hom (r : ArcOrder f m d) (s : ArcOrder f p e) :
    ArcOrder f (homFrame m p) (e-d) := by
  obtain ⟨u,V,v,n,_⟩ := id r
  obtain ⟨_,O,o,q,_⟩ := id s
  let n' := n.restrict (homOfLE (inf_le_left : V ⊓ O ≤ V))
  let q' := q.restrict (homOfLE (inf_le_right : V ⊓ O ≤ O))
  have w : f (closedPoint (PowerSeries K)) ∈ V ⊓ O := ⟨v,o⟩
  have a := r.compare n' u w
  have b := s.compare q' u w
  refine ⟨u,V ⊓ O,w,homFrame n' q',?_⟩
  rw [(eq_div_iff a.ne).mpr (ratioAt_hom (genericArc f) u (generic_in f w)
    (m:=m) (n:=n') (p:=p) (q:=q'))]
  exact b.div a

theorem ArcOrder.dual (r : ArcOrder f m d) : ArcOrder f (dualFrame m) (-d) := by
  obtain ⟨u,_⟩ := id r
  have b := r.hom (ArcOrder.one u)
  rw [zero_sub] at b
  exact b

theorem ArcOrder.prod (r : ArcOrder f m d) (s : ArcOrder f p e) :
    ArcOrder f (prodFrame m p) (d+e) := by
  have b := r.dual.hom s
  rw [sub_neg_eq_add,add_comm e d] at b
  exact b
end

end
end EPI.FastChain.Overlap
