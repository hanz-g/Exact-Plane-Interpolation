import BiranIIOverlapPower
import BiranIISections

/-! Sections in a secondary trivialization with transition function v.
    The local coordinate of a rational section z is z*v on this chart. -/
namespace BiranII
noncomputable section
variable {K B L : Type*} [Field K] [CommRing B] [Algebra K B]
  [Field L] [Algebra K L] [Algebra B L] [IsScalarTower K B L]

def chartSections (K B : Type*) [Field K] [CommRing B] [Algebra K B]
    [Algebra K L] [Algebra B L] [IsScalarTower K B L] (v : L) : Submodule K L :=
  (LinearMap.range (fieldEmbedding K B L)).comap (LinearMap.mulRight K v)

theorem mem_chart_sections (v z : L) :
    z ∈ chartSections K B v ↔ ∃ t : B, algebraMap B L t = z*v := Iff.rfl

variable {ι : Type*} (q : ι → B →ₐ[K] K)

def changedSections (v : L) (n : ι → ℕ) : Submodule K L :=
  (⨅ i, onBlowup (L := L) q i (n i)).comap (LinearMap.mulRight K v)

theorem mem_changed_sections (v z : L) (n : ι → ℕ) :
    z ∈ changedSections q v n ↔ ∀ i, exceptionalOrder (atPoint (q i)) (n i) (z*v) := by
  rw [changedSections,Submodule.mem_comap,Submodule.mem_iInf]
  rfl

end
end BiranII
