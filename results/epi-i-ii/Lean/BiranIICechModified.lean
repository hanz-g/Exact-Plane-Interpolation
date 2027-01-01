import BiranIICechRees

/-! Indexed chart family, retaining the old chart iff it saw no marks. -/
namespace BiranII
noncomputable section
variable {K A L ι : Type*} [Field K] [CommRing A] [Algebra K A] [Field L]
  [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
  (p : ι → A →ₐ[K] K) (n : ι → ℕ) (v : L) (hv : v ≠ 0)

abbrev modifiedLabel := (PLift (IsEmpty ι)) ⊕ exceptionalLabel p

def modifiedChart : modifiedLabel p → CoefficientChart K L :=
  Sum.elim (fun _ => ordinaryCoefficient K A v hv) (exceptionalCoefficient p n v hv)

theorem modified_legs :
    legSections (modifiedChart p n v hv) = revisedChart p v n := by
  ext z
  rw [mem_legs,revised_cases,← exceptional_legs p n v hv z,mem_legs]
  constructor
  · intro h
    exact ⟨fun e => h (.inl ⟨e⟩),fun t => h (.inr t)⟩
  rintro ⟨a,b⟩ (e|t)
  · exact a e.down
  exact b t

end
end BiranII
