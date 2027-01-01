import EPI.AdjointResidual

/-! Linear dimensions of affine quotients and filtered images. Specialize
the ordinary rank-nullity formula to a subspace of the source. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable (A : Ideal (R K))

theorem restrict_count {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (U : Submodule K V) [Module.Finite K U] (F : V →ₗ[K] W) :
    finrank K (U.map F) + finrank K (U ⊓ ker F : Submodule K V) = finrank K U := by
  have x : (ker (F.domRestrict U)).map U.subtype = U ⊓ ker F := by
    ext v
    rw [Submodule.mem_inf]
    constructor
    · rintro ⟨a,h,rfl⟩
      exact ⟨a.property,h⟩
    · rintro ⟨h,y⟩
      exact ⟨⟨v,h⟩,y,rfl⟩
  have t := (F.domRestrict U).finrank_range_add_finrank_ker
  rw [range_domRestrict,(Submodule.equivMapOfInjective U.subtype U.subtype_injective
    (ker (F.domRestrict U))).finrank_eq,x] at t
  exact t

abbrev colength := finrank K (R K ⧸ A)

def sections (s : ℕ) := cut K s ⊓ A.restrictScalars K

theorem mem_sections (s : ℕ) (f : R K) :
    f ∈ sections A s ↔ f ∈ cut K s ∧ f ∈ A := Iff.rfl

theorem ker_proj : ker (proj A).toLinearMap = A.restrictScalars K := by
  ext f
  exact mem_ker.trans (proj_zero A)

theorem piece_dim (s : ℕ) :
    finrank K (piece A s) + finrank K (sections A s) = tri s := by
  have t := restrict_count (cut K s) (proj A).toLinearMap
  rw [ker_proj,cut_size] at t
  exact t

end
end EPI.Adjoint
