import BiranIISecondary

/-! The entire glued space of rational sections on the modified atlas
    agrees with one moving chart intersected with the unchanged others. -/
namespace BiranII
noncomputable section
variable {K A L ι ρ : Type*} [Field K] [CommRing A] [Algebra K A]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
  (B : ρ → Type*) [∀ j, CommRing (B j)] [∀ j, Algebra K (B j)] [∀ j, Algebra (B j) L]
  [∀ j, IsScalarTower K (B j) L] (v : ρ → L)

def sideSections (K : Type*) [Field K] [Algebra K L]
    [∀ j, Algebra K (B j)] [∀ j, IsScalarTower K (B j) L] (v : ρ → L) : Submodule K L :=
  ⨅ j, chartSections K (B j) (v j)

def atlasSections (n : ι → ℕ) (x : ι → A →ₐ[K] K) : Submodule K L :=
  (⨅ i, onBlowup (L := L) x i (n i)) ⊓ ⨅ j, secondary x n (B j) (v j)

theorem mem_atlas (n : ι → ℕ) (x : ι → A →ₐ[K] K) (z : L) :
    z ∈ atlasSections B v n x ↔
      (∀ i, exceptionalOrder (atPoint (x i)) (n i) z) ∧
      ∀ j, z ∈ secondary x n (B j) (v j) := by
  rw [atlasSections,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_iInf]
  rfl

variable [CharZero K] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [IsFractionRing A L] [∀ j, IsDomain (B j)] [∀ j, IsNoetherianRing (B j)]
  [∀ j, IsIntegrallyClosed (B j)] [∀ j, IsFractionRing (B j) L]

theorem atlas_agrees [Nonempty ι] (h : ∀ j, regularTransition (K := K) A (B j) (v j))
    (T : Frame K A) (ht : ∀ p : A →ₐ[K] K, cotangentIdentity T p)
    (n : ι → ℕ) (x : ι → A →ₐ[K] K) :
    atlasSections B v n x = upstairs (fun p : A →ₐ[K] K => p) (sideSections B K v) n x := by
  ext z
  rw [mem_atlas,mem_upstairs,sideSections,Submodule.mem_iInf]
  refine ⟨fun e => ⟨fun j => secondary_down x n (v j) T (e.2 j),e.1⟩,?_⟩
  rintro ⟨hz,hx⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨a,_,rfl⟩ := (exceptional_descent T _ (ht (x i)) _ z).mp (hx i)
  have ha : ∀ i, a ∈ atPoint (x i) ^ n i := fun i =>
    (exceptional_ideal_iff (L := L) T _ (ht (x i)) _ a).mp (hx i)
  exact ⟨hx,fun j => secondary_lift x n _ (h j) ha _ rfl (hz j)⟩

end
end BiranII
