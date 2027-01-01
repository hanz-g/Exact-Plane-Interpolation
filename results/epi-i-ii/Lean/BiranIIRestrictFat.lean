import BiranIIDefectOne

/-! Apply the same single-defect bound after imposing arbitrary old
    linear conditions, preserving exactly the three intersections. -/
namespace BiranII
open Module
noncomputable section
variable {K A V U ι : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V] (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A)
  (W : Submodule K V)

theorem restrict_size (R : Submodule K V) :
    finrank K (R.comap W.subtype) = finrank K (W ⊓ R : Submodule K V) := by
  rw [← Submodule.finrank_map_subtype_eq W (R.comap W.subtype),Submodule.map_comap_subtype]

theorem restrict_fat (u : U) (k : ℕ) :
    finrank K (fatAt ev (C.comp W.subtype) u k) =
      finrank K (W ⊓ fatAt ev C u k : Submodule K V) :=
  restrict_size W (fatAt ev C u k)

theorem restrict_many (n : ι → ℕ) (x : ι → U) :
    finrank K (fatAtMany ev (C.comp W.subtype) n x) =
      finrank K (W ⊓ fatAtMany ev C n x : Submodule K V) := by
  have e : fatAtMany ev (C.comp W.subtype) n x = (fatAtMany ev C n x).comap W.subtype := by
    ext v
    rw [Submodule.mem_comap,mem_fatAtMany,mem_fatAtMany]
    rfl
  rw [e,restrict_size]

end
end BiranII
