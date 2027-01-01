import EPIPaperICommonOverlapOrdinaryNormalizationBasis

/-! I, §7.5. Ratios on a normalized arc, coefficients of ordinary sections and the unit of a stalk coordinate. -/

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
/-! I, §7.5. Evaluate a change on the curve using the corresponding punctured normalization arc. -/
open IsLocalRing Coordinate Completion Coarse
variable {Y : Scheme.{u}} {L : Type u} [Field L] {K : Type u} [Field K]
    (p : Y ⟶ X) (m : LineFrame M U) (n : LineFrame M V)

theorem gen_preimage (a : W ≤ U) :
    gen (m.onPreimage p) (p.preimage_mono a) = p.pullbackSections M W (gen m a) :=
  p.pullbackSections_restrict M U (homOfLE a) m.section₀

theorem ratioAt_pull (y : Spec (.of L) ⟶ Y)
    (u : (y ≫ p) (closedPoint L) ∈ U) (v : (y ≫ p) (closedPoint L) ∈ V) :
    ratioAt (y ≫ p) m n u v =
      ratioAt y (m.onPreimage p) (n.onPreimage p) u v := by
  have a : U ⊓ V ≤ U := inf_le_left
  have b : U ⊓ V ≤ V := inf_le_right
  have x : (y ≫ p) (closedPoint L) ∈ U ⊓ V := ⟨u,v⟩
  have h : gen (m.onPreimage p) (p.preimage_mono a) =
      p.app (U ⊓ V) (factorOn m n a b) • gen (n.onPreimage p) (p.preimage_mono b) := by
    rw [gen_preimage p m a,gen_preimage p n b,factorOn_spec m n a b]
    exact (p.pullbackSections M _).map_smulₛₗ _ _
  rw [ratioAt_on _ _ _ _ _ a b x,Completion.read_comp]
  exact (ratioAt_eq y _ _ _ _ (p.preimage_mono a) (p.preimage_mono b) x h).symm

theorem ratioAt_congr {x y : Spec (.of L) ⟶ X} (e : x = y)
    (u : x (closedPoint L) ∈ U) (v : x (closedPoint L) ∈ V)
    (u' : y (closedPoint L) ∈ U) (v' : y (closedPoint L) ∈ V) :
    ratioAt x m n u v = ratioAt y m n u' v' := by subst y;rfl

theorem ArcOrder.compare_down {p : Y ⟶ X} {f : Spec (.of (PowerSeries K)) ⟶ Y}
    {m : LineFrame M U} {d : ℤ} (w : ArcOrder f (m.onPreimage p) d)
    (u : genericArc (f ≫ p) (closedPoint (LaurentSeries K)) ∈ U)
    (v : (f ≫ p) (closedPoint (PowerSeries K)) ∈ V) :
    HasOrder (ratioAt (genericArc (f ≫ p)) m n u (generic_in (f ≫ p) v)) d := by
  have h := w.compare (n.onPreimage p) u v
  have e : genericArc (f ≫ p) = genericArc f ≫ p := (Category.assoc _ _ _).symm
  rw [ratioAt_congr m n e u _ u (generic_in f (U:=p ⁻¹ᵁ V) v)]
  erw [ratioAt_pull p m n (genericArc f) u (generic_in f (U:=p ⁻¹ᵁ V) v)]
  exact h
end

section
/-! I, §7.5. Recover the local coefficient of every total section from the same open frame at the generic point. -/
open IsLocalRing Coordinate Completion Coarse
variable {Y : Scheme.{u}} {L : Type u} [Field L] {p : Y ⟶ X} {J T : Y.Opens}
    (a : OnFibre p M T) (h : J ≤ T) (k : J ≤ p ⁻¹ᵁ U)
    {n : LineFrame M V} {j : V ⟶ U} {z : Γ(M,U)} {r : Γ(X,V)}

theorem OnFibre.factor_value (v : J ≤ p ⁻¹ᵁ V)
    (b : shrink M j z = r • n.section₀) :
    factorOn a.gen₀ (n.onPreimage p) h v * a.value h k z = p.appLE V J v r := by
  rw [← a.value_shrink h k j v z,mul_comm]
  apply ((n.onPreimage p).frame J (homOfLE v)).injective
  change (_ * _) • gen (n.onPreimage p) v = _ • gen (n.onPreimage p) v
  rw [mul_smul,← factorOn_spec]
  exact (a.coord_apply _ _).trans ((congrArg (p.pullbackSectionsLE M V J v) b).trans
    ((p.pullbackSectionsLE M V J v).map_smulₛₗ r n.section₀))

theorem OnFibre.read_value (y : Spec (.of L) ⟶ Y)
    (w : y (closedPoint L) ∈ J) (v : (y ≫ p) (closedPoint L) ∈ V)
    (b : shrink M j z = r • n.section₀) :
    ratioAt y a.gen₀ (n.onPreimage p) (h w) v * Completion.read y w (a.value h k z) =
      Completion.read (y ≫ p) v r := by
  let E := J ⊓ p ⁻¹ᵁ V
  have g : y (closedPoint L) ∈ E := ⟨w,v⟩
  let i : E ⟶ J := homOfLE inf_le_left
  have l : E ≤ p ⁻¹ᵁ V := inf_le_right
  have s : factorOn a.gen₀ (n.onPreimage p) (i.le.trans h) l * baseMap i (a.value h k z) =
      baseMap (homOfLE l) (p.app V r) :=
    (congrArg (factorOn a.gen₀ (n.onPreimage p) (i.le.trans h) l * ·)
      (a.value_res h k i z)).trans (a.factor_value (i.le.trans h) (i.le.trans k) l b)
  have e := ratioAt_on y a.gen₀ (n.onPreimage p) (h w) v (i.le.trans h) l g
  have t := Coordinate.read_res i g (a.value h k z)
  have q := congrArg (Completion.read y g) s
  rw [map_mul] at q
  exact (congrArg₂ (· * ·) e t.symm).trans (q.trans
    ((Coordinate.read_res (homOfLE l) g (p.app V r)).trans
      (Completion.read_comp y p v r).symm))
end

section
/-! I, §7.5. A local generator reads as a unit in any free stalk coordinate. -/
variable {x : X} (e : M.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x)
    (n : LineFrame M V)

theorem frame_germ_unit (v : x ∈ V) :
    IsUnit (e (M.presheaf.germ V x v n.section₀)) := by
  obtain ⟨W,l,w,z,h⟩ := M.presheaf.exists_le_germ_eq (e.symm 1) v
  obtain ⟨r,rfl⟩ := (n.frame W (homOfLE l)).surjective z
  have b := (congrArg e h).trans (e.apply_symm_apply 1)
  rw [M.germ_smul,M.presheaf.germ_res_apply,e.map_smul] at b
  exact IsUnit.of_mul_eq_one_right (X.presheaf.germ W x w r) b

theorem local_coefficient (u : x ∈ U) (v : x ∈ V) (j : V ⟶ U)
    {z : Γ(M,U)} {r : Γ(X,V)} (a : shrink M j z = r • n.section₀) :
    e (M.presheaf.germ U x u z) =
      X.presheaf.germ V x v r * e (M.presheaf.germ V x v n.section₀) := by
  have b := congrArg (M.presheaf.germ V x v) a
  change M.presheaf.germ V x v (M.presheaf.map j.op z) = _ at b
  rw [M.presheaf.germ_res_apply,M.germ_smul] at b
  exact (congrArg e b).trans (e.map_smul _ _)
end

end
end EPI.FastChain.Overlap
