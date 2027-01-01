import BiranIISmoothSecondary
import BiranIIAtlas

/-! Every overlap incidence comes from a single marked point. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} {L ι ρ : Type*} [Field K] [CommRing A] [Algebra K A]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
  (B : ρ → Type*) [∀ j, CommRing (B j)] [∀ j, Algebra K (B j)] [∀ j, Algebra (B j) L]
  [∀ j, IsScalarTower K (B j) L] (v : ρ → L)

variable [CharZero K] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [IsFractionRing A L] [∀ j, IsDomain (B j)] [∀ j, IsNoetherianRing (B j)]
  [∀ j, IsIntegrallyClosed (B j)] [∀ j, IsFractionRing (B j) L]

theorem smooth_atlas [Nonempty ι] (h : ∀ j, regularTransition (K := K) A (B j) (v j))
    (sep : ∀ d, (∀ z : A →ₐ[K] K, z d = 0) → d = 0)
    (sm : smoothLift K A) (dim : ∀ z : A →ₐ[K] K, dimensionTwo z)
    (n : ι → ℕ) (x : ι → A →ₐ[K] K) :
    atlasSections B v n x = upstairs (fun p : A →ₐ[K] K => p) (sideSections B K v) n x := by
  ext z
  rw [mem_atlas,mem_upstairs,sideSections,Submodule.mem_iInf]
  refine ⟨fun e => ⟨fun j => smooth_secondary x n (v j) sep sm dim (e.2 j),e.1⟩,?_⟩
  rintro ⟨hz,hx⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨a,_,rfl⟩ := (smooth_descent (x i) sep sm dim _ z).mp (hx i)
  have ha : ∀ i, a ∈ atPoint (x i) ^ n i := fun i =>
    (smooth_exceptional (L := L) (x i) sep sm dim _ a).mp (hx i)
  exact ⟨hx,fun j => secondary_lift x n _ (h j) ha _ rfl (hz j)⟩

end
end BiranII
