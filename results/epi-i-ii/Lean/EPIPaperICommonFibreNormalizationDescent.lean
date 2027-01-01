import EPIPaperICommonFibreNormalizationMap

/-! I, §7.5. Construct the two conductor differences. Under the exact normalization sequence a morphism descends uniquely precisely when its two pairs of branch values agree. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V T : X.Modules}
    {m : ℕ} (g : Y ⟶ X)


section
/-! Compare the two restrictions over a node in the same pullback of the source and target. -/
variable {Z : Scheme.{u}} {x : Z ⟶ X}

structure OverBranch (g : Y ⟶ X) (x : Z ⟶ X) where
  y : Z ⟶ Y
  w : y ≫ g = x

abbrev lifted (g : Y ⟶ X) (T : X.Modules) := (pullback g).obj T
abbrev back (g : Y ⟶ X) (V : X.Modules) := (pushforward g).obj (lifted g V)
abbrev inclusion (g : Y ⟶ X) (T : X.Modules) : T ⟶ back g T :=
  (pullbackPushforwardAdjunction g).unit.app T

def toBack (j : lifted g T ⟶ lifted g V) : T ⟶ back g V :=
  (pullbackPushforwardAdjunction g).homEquiv _ _ j

theorem toBack_pull (j : T ⟶ V) :
    toBack g ((pullback g).map j) = j ≫ inclusion g V :=
  ((pullbackPushforwardAdjunction g).unit.naturality j).symm

namespace OverBranch
variable {g} (s : OverBranch g x)

def cmp : pullback x ≅ pullback g ⋙ pullback s.y :=
  pullbackCongr s.w.symm ≪≫ (pullbackComp s.y g).symm

def value (j : lifted g T ⟶ lifted g V) : lifted x T ⟶ lifted x V :=
  s.cmp.hom.app T ≫ (pullback s.y).map j ≫ s.cmp.inv.app V

theorem value_pull (j : T ⟶ V) : s.value ((pullback g).map j) = (pullback x).map j := by
  unfold value
  rw [← Functor.comp_map, ← NatTrans.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]

end OverBranch
end

section
/-! The actual conductor evaluation on the direct image, and its formula on every adjoint column. -/
variable {Z : Scheme.{u}} {x : Z ⟶ X}

namespace OverBranch
variable {g} (s : OverBranch g x)

def evaluate (V : X.Modules) : back g V ⟶ back x V :=
  toBack x (s.cmp.hom.app (back g V) ≫
    (pullback s.y).map ((pullbackPushforwardAdjunction g).counit.app (lifted g V)) ≫
    s.cmp.inv.app V)

theorem test (j : lifted g T ⟶ lifted g V) :
    toBack g j ≫ s.evaluate V = toBack x (s.value j) := by
  unfold evaluate toBack value
  rw [← Adjunction.homEquiv_naturality_left, s.cmp.hom.naturality_assoc,
    Functor.comp_map, ← Functor.map_comp_assoc]
  have h := ((pullbackPushforwardAdjunction g).homEquiv T (lifted g V)).symm_apply_apply j
  rw [Adjunction.homEquiv_symm_apply] at h
  rw [h]

theorem included (V : X.Modules) : inclusion g V ≫ s.evaluate V = inclusion x V := by
  have h := s.test ((pullback g).map (𝟙 V))
  rw [toBack_pull,Category.id_comp,value_pull,toBack_pull,Category.id_comp] at h
  exact h

end OverBranch
end

section
/-! The node condition is equality of the two actual maps in a common fibre. -/
variable {Z : Scheme.{u}}
structure NodePair (g : Y ⟶ X) (Z : Scheme.{u}) where
  x : Z ⟶ X
  l : OverBranch g x
  r : OverBranch g x

namespace NodePair
variable {g} (s : NodePair g Z)

def delta (V : X.Modules) : back g V ⟶ back s.x V :=
  s.l.evaluate V - s.r.evaluate V

def Matches (j : lifted g T ⟶ lifted g V) : Prop := s.l.value j = s.r.value j

theorem delta_unit (V : X.Modules) : inclusion g V ≫ s.delta V = 0 := by
  rw [delta,Preadditive.comp_sub,OverBranch.included,OverBranch.included,sub_self]

theorem delta_zero (j : lifted g T ⟶ lifted g V) :
    toBack g j ≫ s.delta V = 0 ↔ s.Matches j := by
  rw [delta,Preadditive.comp_sub,OverBranch.test,OverBranch.test,sub_eq_zero]
  exact ((pullbackPushforwardAdjunction s.x).homEquiv _ _).injective.eq_iff

theorem pull_matches (j : T ⟶ V) : s.Matches ((pullback g).map j) := by
  rw [Matches,OverBranch.value_pull,OverBranch.value_pull]

end NodePair
end

section
/-! Under exactness of the normalization sequence, checking the two node equations is necessary and sufficient for unique descent. -/
variable {Z : Scheme.{u}}
namespace NodePair
open CategoryTheory.Limits hiding pullback
variable {g} (s t : NodePair g Z)

def differences (V : X.Modules) : back g V ⟶ (back s.x V ⨯ back t.x V) :=
  prod.lift (s.delta V) (t.delta V)

def conductor (V : X.Modules) : ShortComplex X.Modules :=
  ShortComplex.mk (inclusion g V) (s.differences t V) (by
    apply prod.hom_ext <;> simp only [differences,Category.assoc,prod.lift_fst,
      prod.lift_snd,delta_unit,Limits.zero_comp])

theorem kernel_iff (j : lifted g T ⟶ lifted g V) :
    toBack g j ≫ s.differences t V = 0 ↔ s.Matches j ∧ t.Matches j := by
  rw [← s.delta_zero,← t.delta_zero]
  constructor
  · intro h
    exact ⟨by simpa only [differences,Category.assoc,prod.lift_fst,Limits.zero_comp] using
        congrArg (· ≫ prod.fst) h,
      by simpa only [differences,Category.assoc,prod.lift_snd,Limits.zero_comp] using
        congrArg (· ≫ prod.snd) h⟩
  · rintro ⟨h,k⟩
    apply prod.hom_ext <;> simp only [differences,Category.assoc,prod.lift_fst,
      prod.lift_snd,Limits.zero_comp,h,k]

theorem unique_descent [Mono (inclusion g V)] (ex : (s.conductor t V).Exact)
    (j : lifted g T ⟶ lifted g V) :
    (∃! a : T ⟶ V, (pullback g).map a = j) ↔ s.Matches j ∧ t.Matches j := by
  constructor
  · rintro ⟨a,rfl,_⟩
    exact ⟨s.pull_matches _,t.pull_matches _⟩
  · intro h
    have : Mono (s.conductor t V).f := ‹Mono (inclusion g V)›
    obtain ⟨a,ha⟩ := ex.lift' (toBack g j) ((s.kernel_iff t j).mpr h)
    change a ≫ inclusion g V = toBack g j at ha
    refine ⟨a,?_,?_⟩
    · apply ((pullbackPushforwardAdjunction g).homEquiv T (lifted g V)).injective
      exact (toBack_pull g a).trans ha
    · intro b hb
      apply (cancel_mono (inclusion g V)).mp
      exact (toBack_pull g b).symm.trans ((congrArg (toBack g) hb).trans ha.symm)

end NodePair
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
