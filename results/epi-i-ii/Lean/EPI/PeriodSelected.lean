import EPI.PeriodChoice
import EPI.RotationResult

/-! A single witness in the critical strip. The geometric transfer remains explicit, without a separate choice or nonresonance hypothesis. -/
namespace EPI.Period
noncomputable section
set_option autoImplicit false
open EPI.Tail EPI.Moment.Rotation

variable {K S : Type*} [Field K] [CommRing S] [IsDomain S] [CharZero K] {w : K}
  {d m : ℕ}

/-- One complete numerical witness, with the actual fast Taylor ranks
and no exceptional scalar equality in either slow degree. -/
theorem Place.selected (u : Place S K w) (s : Strip d m) (v : 8184 ≤ m) :
    ∃ r : Model d m, r.Ranks ∧ Clean w d m r.b := by
  rcases ranked s v with ⟨r,p,a⟩|⟨r,t,⟨p,q,x,y⟩,a,b⟩
  · exact ⟨r,a,u.short p⟩
  rcases u.pair p q x y with e|e
  · exact ⟨r,a,e⟩
  exact ⟨t,b,e⟩

/-- Only the passage from the normalized ranks and nonresonance to the
actual linked limit is used in this reduction. -/
def Transfer (w : K) (d m : ℕ) := ∀ r : Model d m,
  r.Ranks → Clean w d m r.b → Nonempty (Limit d m r.a r.b r.z)

theorem Place.exact (u : Place S K w) (s : Strip d m) (a : 8184 ≤ m → Transfer w d m)
    (L : Type*) [Field L] [CharZero L] :
    BiranII.genericExact L (fun _ : Fin 10 => m) (d+1) := by
  apply exact_of_assembly L s
  intro v
  exact ⟨⟨fun r => Clean w d m r.b,fun _ p => u.short p,
    fun _ _ h => u.pair h.1 h.2.1 h.2.2.1 h.2.2.2,fun r h g => a v r g h⟩⟩

end
end EPI.Period
