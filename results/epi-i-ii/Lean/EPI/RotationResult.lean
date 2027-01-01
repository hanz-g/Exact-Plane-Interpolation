import EPI.RotationStrip
import EPI.TailCriteria
import EPI.Range8183

/-! All orders in the critical strip. The sole remaining geometric interface outside the unconditional matrix range is the slow alternative and the construction of a compatible divided limit from normalized data. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
open EPI.Tail EPI.Roster.Five EPIShared.ActualAtSitesMatrix BiranII

variable {d m : ℤ}

def Model.Ranks (u : Model d m) :=
  ∀ (K : Type) [Field K] [CharZero K] (x : Fin 3 → K), (∀ i, x i ≠ 0) →
    Function.Injective (u.jets x (Tail.e d m)) ∧
    Function.Surjective (u.jets x (Tail.e d m+1)) ∧
    (Module.finrank K (LinearMap.ker (u.jets x (Tail.e d m+1))):ℤ) = u.a-u.δ

theorem Model.ranks (u : Model d m) : u.Ranks := fun _ _ _ _ v => u.rank v

theorem ranked {d m : ℕ} (s : Strip d m) (p : 8184 ≤ m) :
    (∃ u : Model d m, ShortSpan d m u.b ∧ u.Ranks) ∨
    (∃ u v : Model d m, Separated u v ∧ u.Ranks ∧ v.Ranks) := by
  rcases strip s p with ⟨u,h⟩|⟨u,v,h⟩
  · exact Or.inl ⟨u,h,u.ranks⟩
  exact Or.inr ⟨u,v,h,u.ranks,v.ranks⟩

/-- Conditional reduction. Neither a general fast-window theorem nor two
separate choices of lifts in degrees e and e+1 are required. Constructing
the divided limit still requires geometry on the smooth curves. -/
structure Assembly (d m : ℤ) where
  Slow : Model d m → Prop
  single : ∀ u, ShortSpan d m u.b → Slow u
  pair : ∀ u v, Separated u v → Slow u ∨ Slow v
  lift : ∀ u, Slow u → u.Ranks → Nonempty (Limit d m u.a u.b u.z)

theorem Assembly.bound (g : Assembly d m) (u : Model d m) (p : g.Slow u) (v : u.Ranks) :
    sections d m ≤ H d m := by
  obtain ⟨l⟩ := g.lift u p v
  exact l.bound u.parameters.residual

theorem Assembly.strip_bound {d m : ℕ} (g : Assembly d m) (s : Strip d m) (p : 8184 ≤ m) :
    sections d m ≤ H d m := by
  rcases ranked s p with ⟨u,h,x⟩|⟨u,v,h,x,y⟩
  · exact g.bound u (g.single u h) x
  rcases g.pair u v h with w|w
  · exact g.bound u w x
  exact g.bound v w y

theorem exact_of_assembly (K : Type*) [Field K] [CharZero K] {d m : ℕ}
    (s : Strip d m) (g : 8184 ≤ m → Nonempty (Assembly d m)) :
    BiranII.genericExact K (fun _ : Fin 10 => m) (d+1) := by
  rcases lt_or_ge m 8184 with t|t
  · have v : 0 < m := by exact_mod_cast s.2.1
    exact (through8183 m v t).exact s K
  obtain ⟨c⟩ := g t
  have h := c.strip_bound s t
  rw [sections,H,Int.toNat_natCast,Int.toNat_natCast] at h
  have y : EPIShared.ActualAtSitesMatrix.genericDim (fun _ : Fin 10 => m) (d+1) ≤
      (χ d m).toNat := by omega
  exact EPI.Sextic.exact_of_bound K y le_rfl

end
end EPI.Moment.Rotation
