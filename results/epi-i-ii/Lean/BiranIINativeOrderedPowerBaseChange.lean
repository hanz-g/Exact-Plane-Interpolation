import BiranIINativeOrderedSchemePower
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The actual finite ordered Cartesian power commutes with the given
actual base change. This uses the universal property of each existing
native ordered power and the actual surface square, retaining every
ordered projection and the ground map. No replacement parameter space. -/
namespace BiranII.NativeOrderedPowerBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe u
open BiranII.NativeOrderedSchemePower

private theorem ordered_ext {X S Z : Scheme.{u}} (p : X ⟶ S) (n : ℕ)
    (f g : Z ⟶ orderedPower p n)
    (hG : f ≫ orderedGround p n = g ≫ orderedGround p n)
    (hP : ∀ i, f ≫ orderedProjection p n i = g ≫ orderedProjection p n i) : f = g := by
  obtain ⟨z,_,hu⟩ := actual_orderedPower_product p n (g ≫ orderedGround p n)
    (fun i => g ≫ orderedProjection p n i) (by
      intro i
      rw [Category.assoc,orderedProjection_ground])
  exact (hu f ⟨hG,hP⟩).trans (hu g ⟨rfl,fun _ => rfl⟩).symm

theorem actual_native_ordered_power_basechange
    {X X' S S' : Scheme.{u}} (p : X ⟶ S) (p' : X' ⟶ S')
    (a : S' ⟶ S) (b : X' ⟶ X) (H : IsPullback b p' p a) (n : ℕ) :
    ∃ g : orderedPower p' n ⟶ orderedPower p n,
      IsPullback g (orderedGround p' n) (orderedGround p n) a ∧
      ∀ i, g ≫ orderedProjection p n i = orderedProjection p' n i ≫ b := by
  classical
  obtain ⟨g,hg,_⟩ := actual_orderedPower_product p n (orderedGround p' n ≫ a)
    (fun i => orderedProjection p' n i ≫ b) (by
      intro i
      rw [Category.assoc,H.w,← Category.assoc,orderedProjection_ground])
  let m (s : PullbackCone (orderedGround p n) a) (i : Fin n) : s.pt ⟶ X' :=
    H.lift (s.fst ≫ orderedProjection p n i) s.snd (by
      rw [Category.assoc,orderedProjection_ground]
      exact s.condition)
  have hm₁ (s : PullbackCone (orderedGround p n) a) (i : Fin n) :
      m s i ≫ b = s.fst ≫ orderedProjection p n i := H.lift_fst _ _ _
  have hm₂ (s : PullbackCone (orderedGround p n) a) (i : Fin n) :
      m s i ≫ p' = s.snd := H.lift_snd _ _ _
  have hex (s : PullbackCone (orderedGround p n) a) :
      ∃ d : s.pt ⟶ orderedPower p' n,
        d ≫ orderedGround p' n = s.snd ∧
        ∀ i, d ≫ orderedProjection p' n i = m s i :=
    (actual_orderedPower_product p' n s.snd (m s) (hm₂ s)).exists
  let d (s : PullbackCone (orderedGround p n) a) : s.pt ⟶ orderedPower p' n :=
    Classical.choose (hex s)
  have hd (s : PullbackCone (orderedGround p n) a) :
      d s ≫ orderedGround p' n = s.snd ∧
      ∀ i, d s ≫ orderedProjection p' n i = m s i :=
    Classical.choose_spec (hex s)
  refine ⟨g,IsPullback.of_isLimit' ⟨hg.1⟩ (PullbackCone.IsLimit.mk _ d ?_ ?_ ?_),hg.2⟩
  · intro s
    apply ordered_ext p n
    · calc
        (d s ≫ g) ≫ orderedGround p n = d s ≫ (g ≫ orderedGround p n) :=
          Category.assoc _ _ _
        _ = d s ≫ (orderedGround p' n ≫ a) := congrArg (fun z => d s ≫ z) hg.1
        _ = (d s ≫ orderedGround p' n) ≫ a := (Category.assoc _ _ _).symm
        _ = s.snd ≫ a := congrArg (fun z => z ≫ a) (hd s).1
        _ = s.fst ≫ orderedGround p n := s.condition.symm
    · intro i
      calc
        (d s ≫ g) ≫ orderedProjection p n i =
            d s ≫ (g ≫ orderedProjection p n i) := Category.assoc _ _ _
        _ = d s ≫ (orderedProjection p' n i ≫ b) := congrArg (fun z => d s ≫ z) (hg.2 i)
        _ = (d s ≫ orderedProjection p' n i) ≫ b := (Category.assoc _ _ _).symm
        _ = m s i ≫ b := congrArg (fun z => z ≫ b) ((hd s).2 i)
        _ = s.fst ≫ orderedProjection p n i := hm₁ s i
  · intro s
    exact (hd s).1
  · intro s l hl₁ hl₂
    apply ordered_ext p' n
    · exact hl₂.trans (hd s).1.symm
    · intro i
      apply H.hom_ext
      · calc
          (l ≫ orderedProjection p' n i) ≫ b = l ≫ (orderedProjection p' n i ≫ b) :=
            Category.assoc _ _ _
          _ = l ≫ (g ≫ orderedProjection p n i) := congrArg (fun z => l ≫ z) (hg.2 i).symm
          _ = (l ≫ g) ≫ orderedProjection p n i := (Category.assoc _ _ _).symm
          _ = s.fst ≫ orderedProjection p n i :=
            congrArg (fun z => z ≫ orderedProjection p n i) hl₁
          _ = m s i ≫ b := (hm₁ s i).symm
          _ = (d s ≫ orderedProjection p' n i) ≫ b :=
            congrArg (fun z => z ≫ b) ((hd s).2 i).symm
      · calc
          (l ≫ orderedProjection p' n i) ≫ p' = l ≫ orderedGround p' n :=
            (Category.assoc _ _ _).trans (congrArg (fun z => l ≫ z) (orderedProjection_ground p' n i))
          _ = s.snd := hl₂
          _ = d s ≫ orderedGround p' n := (hd s).1.symm
          _ = (d s ≫ orderedProjection p' n i) ≫ p' :=
            ((Category.assoc _ _ _).trans
              (congrArg (fun z => d s ≫ z) (orderedProjection_ground p' n i))).symm

end
end BiranII.NativeOrderedPowerBaseChange
