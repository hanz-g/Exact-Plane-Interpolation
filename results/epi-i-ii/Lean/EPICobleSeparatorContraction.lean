import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Away.Basic

/-! Commutation of the two actual localizations used for old Rees charts:
the contraction from the exceptional puncture commutes with extension to
a separator cut. No global choice of a divided equation is needed. -/
noncomputable section
namespace EPI.CobleSeparatorContraction
universe u
variable {R : Type u} [CommRing R]

def exceptionalContraction (u : R) (I : Ideal R) : Ideal R :=
  let e := algebraMap R (Localization.Away u)
  (I.map e).comap e

private theorem mem_exceptionalContraction_iff (u : R) (I : Ideal R) (x : R) :
    x ∈ exceptionalContraction u I ↔ ∃ n : ℕ, u^n*x ∈ I := by
  change algebraMap R (Localization.Away u) x ∈ I.map (algebraMap R (Localization.Away u)) ↔ _
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers u)]
  constructor
  · rintro ⟨_,⟨n,rfl⟩,h⟩
    exact ⟨n,h⟩
  · rintro ⟨n,h⟩
    exact ⟨u^n,⟨n,rfl⟩,h⟩

theorem exceptionalContraction_map_separator (u s : R) (I : Ideal R) :
    let S := Localization.Away s
    let α := algebraMap R S
    (exceptionalContraction u I).map α = exceptionalContraction (α u) (I.map α) := by
  let S := Localization.Away s
  let α : R →+* S := algebraMap R S
  let J : Ideal S := (exceptionalContraction u I).map α
  let L : Ideal S := exceptionalContraction (α u) (I.map α)
  have h (x : R) : α x ∈ J ↔ α x ∈ L := by
    change α x ∈ (exceptionalContraction u I).map α ↔
      α x ∈ exceptionalContraction (α u) (I.map α)
    rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers s),
      mem_exceptionalContraction_iff]
    constructor
    · rintro ⟨_,⟨m,rfl⟩,hm⟩
      obtain ⟨n,hn⟩ := (mem_exceptionalContraction_iff u I (s^m*x)).mp hm
      refine ⟨n,?_⟩
      have hn' : α (u^n*x) ∈ I.map α := by
        rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers s)]
        exact ⟨s^m,⟨m,rfl⟩, by simpa only [mul_left_comm] using hn⟩
      simpa only [map_mul,map_pow] using hn'
    · rintro ⟨n,hn⟩
      have hn' : α (u^n*x) ∈ I.map α := by
        simpa only [map_mul,map_pow] using hn
      rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers s)] at hn'
      obtain ⟨_,⟨m,rfl⟩,hm⟩ := hn'
      refine ⟨s^m,⟨m,rfl⟩,(mem_exceptionalContraction_iff u I (s^m*x)).mpr ⟨n,?_⟩⟩
      simpa only [mul_left_comm] using hm
  have hI : J.under R = L.under R := by
    ext x
    change α x ∈ J ↔ α x ∈ L
    exact h x
  simpa only [IsLocalization.map_under (Submonoid.powers s)] using
    congrArg (Ideal.map (algebraMap R (Localization.Away s))) hI

end EPI.CobleSeparatorContraction
