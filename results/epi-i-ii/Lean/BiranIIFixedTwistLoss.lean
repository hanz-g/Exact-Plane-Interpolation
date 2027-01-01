import BiranIIFilterRows
import BiranIIMulti

/-! Paper II §§3, 5. Compare a fixed simultaneous gluing with the
normalized initial matrix, before any general-position argument. -/
namespace BiranII.FixedTwist
open Module LinearMap
set_option autoImplicit false
noncomputable section
variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (F : ι → ∀ j, V →ₗ[K] Layer K j)
  (A : ι → ∀ j, Submodule K (Layer K j)) (k : ι → ℕ)

/-- All normalized equations. -/
def limitSpace : Submodule K V where
  carrier := {x | ∀ i j, F i j x ∈ A i j}
  zero_mem' i j := by rw [map_zero]; exact (A i j).zero_mem
  add_mem' hx hy i j := by rw [map_add]; exact (A i j).add_mem (hx i j) (hy i j)
  smul_mem' r _ hx i j := by rw [map_smul]; exact (A i j).smul_mem r (hx i j)

/-- Outer sections of orders at least k that can be matched in degree k. -/
def outer : Submodule K V where
  carrier := {x | ∀ i, (∀ j < k i, F i j x = 0) ∧ F i (k i) x ∈ A i (k i)}
  zero_mem' i := by simp
  add_mem' hx hy i := by
    refine ⟨fun j h => ?_, ?_⟩
    · rw [map_add,(hx i).1 j h,(hy i).1 j h,add_zero]
    · rw [map_add]; exact (A i _).add_mem (hx i).2 (hy i).2
  smul_mem' r _ hx i := by
    refine ⟨fun j h => ?_, ?_⟩
    · rw [map_smul,(hx i).1 j h,smul_zero]
    · rw [map_smul]; exact (A i _).smul_mem r (hx i).2

abbrev LowerTarget := ∀ i, ∀ j : Fin (k i), ↥(A i j.val)

def lower : limitSpace F A →ₗ[K] LowerTarget A k :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    ((F i j.val).domRestrict (limitSpace F A)).codRestrict (A i j.val)
      (fun x => x.property i j.val)

def higher : outer F A k →ₗ[K] (∀ i, ∀ j : {m : ℕ // k i < m}, Layer K j.val ⧸ A i j.val) :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    ((A i j.val).mkQ.comp (F i j.val)).domRestrict (outer F A k)

theorem lower_kernel :
    (ker (lower F A k)).map (limitSpace F A).subtype = limitSpace F A ⊓ outer F A k := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨y.property,fun i => ⟨fun j h => ?_,y.property i _⟩⟩
    exact congrArg Subtype.val (congrFun (congrFun (mem_ker.mp hy) i) ⟨j,h⟩)
  · rintro ⟨h,h'⟩
    refine ⟨⟨x,h⟩,mem_ker.mpr ?_,rfl⟩
    funext i j
    exact Subtype.ext ((h' i).1 j.val j.isLt)

theorem higher_kernel :
    (ker (higher F A k)).map (outer F A k).subtype = limitSpace F A ⊓ outer F A k := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨fun i j => ?_,y.property⟩
    change F i j y.val ∈ A i j
    rcases lt_trichotomy j (k i) with h|rfl|h
    · rw [(y.property i).1 j h]; exact (A i j).zero_mem
    · exact (y.property i).2
    · exact (Submodule.Quotient.mk_eq_zero (A i j)).mp
        (congrFun (congrFun (mem_ker.mp hy) i) ⟨j,h⟩)
  · rintro ⟨h,h'⟩
    refine ⟨⟨x,h'⟩,mem_ker.mpr ?_,rfl⟩
    funext i j
    exact (Submodule.Quotient.mk_eq_zero (A i j.val)).mpr (h i j.val)

variable [Fintype ι] [FiniteDimensional K V]

theorem fixed_loss :
    finrank K (LowerTarget A k) + finrank K (outer F A k) =
    finrank K (limitSpace F A) + finrank K (LowerTarget A k ⧸ range (lower F A k)) +
      finrank K (range (higher F A k)) := by
  have a := (lower F A k).finrank_range_add_finrank_ker
  have b := (higher F A k).finrank_range_add_finrank_ker
  have c := (range (lower F A k)).finrank_quotient_add_finrank
  have d := congrArg (fun S : Submodule K V => finrank K S)
    ((lower_kernel F A k).trans (higher_kernel F A k).symm)
  simp only [Submodule.finrank_map_subtype_eq] at d
  omega

end
end BiranII.FixedTwist
