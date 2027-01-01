import EPIPaperICommonOverlapExtensionBaseChange
import EPIPaperICommonSymmetricPullFrame
import EPIPaperICommonSymmetricReadImage
import EPIPaperICommonSymmetricCofinal

/-! I, §7.5. Lift an extension with the prescribed scalar on the closed overlap, retaining both frames under arbitrary pullback. -/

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
/-! I, §7.5. An open trivialization identified by its given frame on every subopen. -/
variable (m : LineFrame M U) (n : LineFrame N U)

abbrev gen (m : LineFrame M U) (h : W ≤ U) : Γ(M,W) :=
  (m.restrict (homOfLE h)).section₀

theorem gen_self : gen m (le_refl U) = m.section₀ := by
  change M.presheaf.map (𝟙 (op U)) _ = _
  rw [M.presheaf.map_id]
  rfl

theorem gen_shrink (h : W ≤ U) (j : V ⟶ W) :
    shrink M j (gen m h) = gen m (j.le.trans h) :=
  nested M m.section₀ (homOfLE h) j (homOfLE (j.le.trans h))

theorem gen_scale (h : W ≤ U) (j : V ⟶ W) (r : Γ(X,W)) :
    shrink M j (r • gen m h) = res j.le r • gen m (j.le.trans h) :=
  ((shrink M j).map_smulₛₗ r (gen m h)).trans (congrArg (res j.le r • ·) (gen_shrink m h j))

def generator (m : LineFrame M U) : IsoOn (unit X) M U where
  app h := (m.restrict (homOfLE h)).synthesis
  natural h j r := (gen_scale m h j r).symm

theorem generator_one (h : W ≤ U) : (generator m).app h (1:Γ(X,W)) = gen m h :=
  one_smul (Γ(X,W)) (gen m h)

def exchange (m : LineFrame M U) (n : LineFrame N U) : IsoOn M N U :=
  (generator m).symm.trans (generator n)

theorem exchange_gen (h : W ≤ U) : (exchange m n).app h (gen m h) = gen n h :=
  (congrArg ((generator n).app h) ((((generator m).app h).symm_apply_eq.mpr
    (generator_one m h).symm) : ((generator m).app h).symm (gen m h) = (1:Γ(X,W)))).trans
    (generator_one n h)
end

section
/-! I, §7.5. A local upper entry is determined by its value at the quotient generator. -/
variable (m : LineFrame M U) (n : LineFrame N U)

def MapOn.scalar (f : MapOn M N U) (c : Γ(X,U)) : MapOn M N U where
  app h := (res h c) • f.app h
  natural h j z := by
    refine (congrArg (res (j.le.trans h) c • ·) (f.natural h j z)).trans ?_
    exact (congrArg (· • shrink N j (f.app h z)) (trans h j.le c).symm).trans
      ((shrink N j).map_smulₛₗ (res h c) (f.app h z)).symm

def coefficient (m : LineFrame M U) (n : LineFrame N U) (c : Γ(X,U)) : MapOn M N U :=
  (exchange m n).toMap.scalar c

theorem coefficient_gen (c : Γ(X,U)) (h : W ≤ U) :
    (coefficient m n c).app h (gen m h) = res h c • gen n h :=
  congrArg (res h c • ·) (exchange_gen m n h)

theorem coefficient_self (c : Γ(X,U)) :
    (coefficient m n c).app (le_refl U) m.section₀ = c • n.section₀ := by
  refine (congrArg ((coefficient m n c).app (le_refl U)) (gen_self m).symm).trans
    ((coefficient_gen m n c _).trans ?_)
  rw [res_self,gen_self]

theorem MapOn.frame_ext (f g : MapOn M N U)
    (a : f.app (le_refl U) m.section₀ = g.app (le_refl U) m.section₀)
    (h : W ≤ U) (s : Γ(M,W)) : f.app h s = g.app h s := by
  let i := homOfLE h
  have b := (f.natural (le_refl U) i m.section₀).trans
    ((congrArg (shrink N i) a).trans (g.natural (le_refl U) i m.section₀).symm)
  obtain ⟨r,rfl⟩ := (m.frame W i).surjective s
  exact ((f.app h).map_smul r _).trans
    ((congrArg (r • ·) b).trans ((g.app h).map_smul r _).symm)
end

section
/-! I, §7.5. The coefficient on any fibre is exactly the restriction of the same scalar. -/
variable (m : LineFrame M U) (n : LineFrame N U)
variable {Y : Scheme.{u}} (p : Y ⟶ X)

theorem coefficient_pull (c : Γ(X,U)) {T : Y.Opens} (h : T ≤ p ⁻¹ᵁ U)
    (s : Γ((pullback p).obj M,T)) :
    ((coefficient m n c).pull p).app h s =
      (coefficient (m.onPreimage p) (n.onPreimage p) (p.app U c)).app h s := by
  refine MapOn.frame_ext (m.onPreimage p) _ _ ?_ h s
  refine ((coefficient m n c).pull_apply p le_rfl m.section₀).trans ?_
  exact (congrArg (p.pullbackSections N U) (coefficient_self m n c)).trans
    (((p.pullbackSections N U).map_smulₛₗ c n.section₀).trans
      (coefficient_self (m.onPreimage p) (n.onPreimage p) _).symm)

theorem coefficient_pull_gen (c : Γ(X,U)) {T : Y.Opens} (h : T ≤ p ⁻¹ᵁ U) :
    ((coefficient m n c).pull p).app h (gen (m.onPreimage p) h) =
      res h (p.app U c) • gen (n.onPreimage p) h :=
  (coefficient_pull m n p c h _).trans (coefficient_gen _ _ _ _)

theorem MapOn.is_coefficient (f : MapOn M N U) :
    ∃ c : Γ(X,U), ∀ (W : X.Opens) (h : W ≤ U) (z : Γ(M,W)),
      f.app h z = (coefficient m n c).app h z := by
  obtain ⟨c,h⟩ := n.at_self.surjective (f.app le_rfl m.section₀)
  exact ⟨c,fun _ => MapOn.frame_ext m f _ (h.symm.trans (coefficient_self m n c).symm)⟩
end

section
/-! I, §7.5. Frame restriction and the coefficient of the transition in a neighbourhood of the mark. -/
variable (m : LineFrame M U) (n : LineFrame N U)
variable {Y : Scheme.{u}} (p : Y ⟶ X)

theorem MapOn.ext {f g : MapOn M N U}
    (a : ∀ (W : X.Opens) (h : W ≤ U) (z : Γ(M,W)), f.app h z = g.app h z) : f = g := by
  cases f with
  | mk f u =>
    cases g with
    | mk g v =>
      have b : @f = @g := by
        funext W h
        exact LinearMap.ext (a W h)
      subst g
      rfl

theorem line_eq {m n : LineFrame M U} (a : m.section₀ = n.section₀) : m = n := by
  cases m
  cases n
  cases a
  rfl

theorem frame_pull_res (h : W ≤ U) :
    (m.restrict (homOfLE h)).onPreimage p =
      (m.onPreimage p).restrict (homOfLE (p.preimage_mono h)) :=
  line_eq (p.pullbackSections_restrict M U (homOfLE h) m.section₀).symm

def entry (m : LineFrame M U) (n : LineFrame N U) (c : Γ(X,U ⊓ O)) : MapOn N M (U ⊓ O) :=
  coefficient (n.restrict (homOfLE inf_le_left)) (m.restrict (homOfLE inf_le_left)) c

theorem entry_pull (c : Γ(X,U ⊓ O)) :
    (entry m n c).pull p = entry (O:=p ⁻¹ᵁ O) (m.onPreimage p) (n.onPreimage p)
      (p.app (U ⊓ O) c) := by
  have z : (entry m n c).pull p =
      coefficient ((n.restrict (homOfLE inf_le_left)).onPreimage p)
        ((m.restrict (homOfLE inf_le_left)).onPreimage p) (p.app (U ⊓ O) c) :=
    MapOn.ext fun _ => coefficient_pull _ _ p _
  rw [frame_pull_res,frame_pull_res] at z
  exact z
end

section
/-! I, §7.5. Construct a coherent extension for any prescribed scalar on the closed overlap. -/
variable (m : LineFrame M U) (n : LineFrame N U)
variable {Y : Scheme.{u}} (p : Y ⟶ X)
variable {D : EPI.ExtRow M N} {c : Γ(X,U ⊓ O)}

/-- The same chosen frames and the same scalar suffice on both
fibres. This uses no flatness of the closed immersion. -/
def framedPull (R : Realization D (entry m n c)) (cover : U ⊔ O = ⊤) :
    Realization (U:=p ⁻¹ᵁ U) (O:=p ⁻¹ᵁ O) (R.pullRow p cover)
      (entry (m.onPreimage p) (n.onPreimage p) (p.app (U ⊓ O) c)) :=
  (entry_pull m n p c) ▸ R.pull p cover

theorem lift_row [M.IsFinitePresentation] [N.IsFinitePresentation]
    (cover : U ⊔ O = ⊤) (a : Function.Surjective (p.app (U ⊓ O)))
    (t : Γ(Y,p ⁻¹ᵁ (U ⊓ O))) :
    ∃ (c : Γ(X,U ⊓ O)) (D : EPI.ExtRow M N) (R : Realization D (entry m n c)),
      p.app (U ⊓ O) c = t ∧ D.E.IsFinitePresentation ∧
      Nonempty (Realization (U:=p ⁻¹ᵁ U) (O:=p ⁻¹ᵁ O) (R.pullRow p cover)
        (entry (m.onPreimage p) (n.onPreimage p) t)) := by
  obtain ⟨c,rfl⟩ := a t
  obtain ⟨D,d,⟨R⟩⟩ := realize (entry m n c) cover
  exact ⟨c,D,R,rfl,d,⟨framedPull m n p R cover⟩⟩
end

end
end EPI.FastChain.Overlap
