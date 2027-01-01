import BiranIIRegularLeg

/-! On each secondary chart keep only the complement of the marks.
    The missing stalk conditions follow from the other chart rather
    than being silently imposed. -/
namespace BiranII
noncomputable section
universe u
variable {K B : Type u} {A L ι : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [Field L] [Algebra K L] [Algebra A L] [Algebra B L]
  [IsScalarTower K B L] (x : ι → A →ₐ[K] K) (v : L)

abbrev outsideLabel (B L : Type*) [CommRing B] [Algebra K B] [Field L] [Algebra A L] [Algebra B L] :=
  {s : B // s ≠ 0 ∧ avoidsMarks x L s}

def outsideSection (B : Type u) [CommRing B] [Algebra K B] [Algebra B L]
    [IsScalarTower K B L] (v z : L) : Prop :=
  ∀ s : outsideLabel x B L, z * v ∈ regularOpen K s.val

theorem outside_lift {z : L} (h : z ∈ chartSections K B v) :
    outsideSection x B v z := by
  obtain ⟨b,hb⟩ := (mem_chart_sections _ _).mp h
  intro t
  rw [← hb]
  exact regular_leg_full t.val b

theorem outside_descent [Fintype ι] [IsFractionRing A L] [Uncountable K] [IsAlgClosed K]
    [Algebra.FiniteType K B] (t : regularTransition (K := K) A B v)
    {z : L} (hz : ∃ a : A, algebraMap A L a = z) (h : outsideSection x B v z) :
    z ∈ chartSections K B v := by
  have e : ∀ q : B →ₐ[K] K, q 1 ≠ 0 → stalkOrder q 0 (z*v) := by
    intro q _
    by_cases hh : ∃ i, mutualPlace (x i) q L
    · obtain ⟨i,hi⟩ := hh
      obtain ⟨a,rfl⟩ := hz
      exact stalk_mul q (overlap_power (x i) q hi.1 (n := 0) (a := a) (by simp)) (t _ _ hi)
    obtain ⟨s,hs,hq⟩ := avoiding_cover (L := L) x q (fun i he => hh ⟨i,he⟩)
    exact regular_leg_stalk q hq (h ⟨s,fun e => hq (by rw [e,map_zero]),hs⟩)
  obtain ⟨r,b,hb⟩ := clear_regular 1 _ e
  rw [map_one,one_pow,mul_one] at hb
  exact (mem_chart_sections _ _).mpr ⟨b,hb.symm⟩

end
end BiranII
