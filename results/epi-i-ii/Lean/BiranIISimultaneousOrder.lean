import BiranIIIsolate
import BiranIIOneChart
import BiranIIClearRegular

/-! Rational sections on the simultaneous rather than individual
    blowups. The coordinate neighbourhood of each exceptional chart
    has all the other centres removed. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} {L ι : Type*} [Field K] [CommRing A] [Algebra K A]
  [Field L] [Algebra A L] (x : ι → A →ₐ[K] K) (n : ι → ℕ)

def simultaneousOrder (z : L) : Prop :=
  ∀ i s, isolates x i s → localTwist (atPoint (x i)) s (n i) z

theorem simultaneous_lift {a : A} (h : ∀ i, a ∈ atPoint (x i) ^ n i) :
    simultaneousOrder x n (algebraMap A L a) := fun i s _ => twist_up _ (h i) s

variable [Uncountable K] [IsAlgClosed K] [Algebra.FiniteType K A]
    [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [IsFractionRing A L]
    [Fintype ι] [Nonempty ι]

theorem simultaneous_regular (hx : Function.Injective x) (hi : ∀ i, atPoint (x i) ≠ ⊥)
    {z : L} (h : simultaneousOrder x n z) : ∃ a : A, algebraMap A L a = z := by
  have hm : ∀ p : A →ₐ[K] K, p 1 ≠ 0 → stalkOrder p 0 z := by
    intro p _
    obtain ⟨i,s,e,hs⟩ := isolated_cover x hx p
    have hs' : s ≠ 0 := fun g => hs (by rw [g,map_zero])
    obtain ⟨r,a,ha⟩ := local_descend _ s _ _ (hi i) hs' (h i s e)
    exact ⟨a,s^r,by simp,by rw [map_pow];exact pow_ne_zero r hs,by rw [map_pow];exact ha⟩
  obtain ⟨r,a,ha⟩ := clear_regular 1 z hm
  rw [map_one,one_pow,mul_one] at ha
  exact ⟨a,ha.symm⟩

end
end BiranII
