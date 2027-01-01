import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-! Literal finite ordered Cartesian powers of the actual scheme over its
actual base. Every successor is the genuine scheme pullback of its
ground map and the preceding ground map. These are the ordered product
projections (actual universal property for arbitrary scheme sources).
For an open ground map the actual projections are universally open. -/
namespace BiranII.NativeOrderedSchemePower
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X S : Scheme.{u}}

def orderedObject (p : X ⟶ S) : ℕ → Over S
  | 0 => Over.mk (𝟙 S)
  | n + 1 => Over.mk (pullback.fst p (orderedObject p n).hom ≫ p)

abbrev orderedPower (p : X ⟶ S) (n : ℕ) : Scheme.{u} :=
  (orderedObject p n).left

abbrev orderedGround (p : X ⟶ S) (n : ℕ) : orderedPower p n ⟶ S :=
  (orderedObject p n).hom

def orderedProjection (p : X ⟶ S) :
    (n : ℕ) → Fin n → (orderedPower p n ⟶ X)
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.cases (pullback.fst p (orderedGround p n))
      (fun j => pullback.snd p (orderedGround p n) ≫ orderedProjection p n j) i

theorem orderedProjection_ground (p : X ⟶ S) (n : ℕ) (i : Fin n) :
    orderedProjection p n i ≫ p = orderedGround p n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change (pullback.snd p (orderedGround p n) ≫ orderedProjection p n j) ≫ p =
        pullback.fst p (orderedGround p n) ≫ p
      rw [Category.assoc, ih j, pullback.condition]

theorem actual_orderedPower_product (p : X ⟶ S) (n : ℕ) {Z : Scheme.{u}}
    (h : Z ⟶ S) (m : Fin n → (Z ⟶ X)) (hm : ∀ i, m i ≫ p = h) :
    ∃! a : Z ⟶ orderedPower p n, a ≫ orderedGround p n = h ∧
      ∀ i, a ≫ orderedProjection p n i = m i := by
  induction n with
  | zero =>
    refine ⟨h, ⟨?_, fun i => Fin.elim0 i⟩, ?_⟩
    · exact Category.comp_id h
    · intro a ha
      exact (Category.comp_id a).symm.trans ha.1
  | succ n ih =>
    obtain ⟨b, hb, huniq⟩ := ih (fun j => m j.succ) (fun j => hm j.succ)
    let a := pullback.lift (m 0) b ((hm 0).trans hb.1.symm)
    have ha₁ : a ≫ pullback.fst p (orderedGround p n) = m 0 :=
      pullback.lift_fst _ _ _
    have ha₂ : a ≫ pullback.snd p (orderedGround p n) = b :=
      pullback.lift_snd _ _ _
    refine ⟨a, ⟨?_, ?_⟩, ?_⟩
    · change a ≫ (pullback.fst p (orderedGround p n) ≫ p) = h
      rw [← Category.assoc, ha₁, hm 0]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ha₁
      · change a ≫ (pullback.snd p (orderedGround p n) ≫
          orderedProjection p n j) = m j.succ
        rw [← Category.assoc, ha₂, hb.2 j]
    · intro a' ha'
      let a'' : Z ⟶ pullback p (orderedGround p n) := a'
      have hf : a'' ≫ pullback.fst p (orderedGround p n) = m 0 := ha'.2 0
      have hg : (a'' ≫ pullback.snd p (orderedGround p n)) ≫ orderedGround p n = h := by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, hf, hm 0]
      have hq : ∀ j : Fin n,
          (a'' ≫ pullback.snd p (orderedGround p n)) ≫ orderedProjection p n j =
            m j.succ := by
        intro j
        exact (Category.assoc _ _ _).trans (ha'.2 j.succ)
      have hs := huniq _ ⟨hg,hq⟩
      change a'' = a
      apply pullback.hom_ext
      · exact hf.trans ha₁.symm
      · exact hs.trans ha₂.symm

theorem orderedGround_universallyOpen (p : X ⟶ S) [UniversallyOpen p] (n : ℕ) :
    UniversallyOpen (orderedGround p n) := by
  induction n with
  | zero =>
    change UniversallyOpen (𝟙 S)
    infer_instance
  | succ n ih =>
    let _ : UniversallyOpen (orderedGround p n) := ih
    change UniversallyOpen (pullback.fst p (orderedGround p n) ≫ p)
    infer_instance

theorem orderedProjection_universallyOpen (p : X ⟶ S) [UniversallyOpen p]
    (n : ℕ) (i : Fin n) : UniversallyOpen (orderedProjection p n i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let _ : UniversallyOpen (orderedGround p n) := orderedGround_universallyOpen p n
    refine Fin.cases ?_ (fun j => ?_) i
    · change UniversallyOpen (pullback.fst p (orderedGround p n))
      infer_instance
    · change UniversallyOpen (pullback.snd p (orderedGround p n) ≫ orderedProjection p n j)
      let _ : UniversallyOpen (orderedProjection p n j) := ih j
      infer_instance

end
end BiranII.NativeOrderedSchemePower
