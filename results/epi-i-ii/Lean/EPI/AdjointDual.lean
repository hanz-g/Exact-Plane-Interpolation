import EPI.AdjointMinimal

/-! The pairing of the affine multiplication algebra is nondegenerate by
construction. Orthogonality gives a dimension inequality in both applications. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable (φ : R K →ₗ[K] K)

abbrev AlgebraOf := R K ⧸ radical φ

def form {V : Type*} [CommRing V] [Algebra K V] (l : V →ₗ[K] K) :
    V →ₗ[K] Module.Dual K V where
  toFun x := l.comp (LinearMap.mulLeft K x)
  map_add' x y := by
    apply LinearMap.ext
    intro v
    change l ((x+y)*v) = l (x*v)+l (y*v)
    rw [add_mul,map_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    change l ((c • x)*v) = c • l (x*v)
    rw [smul_mul_assoc,map_smul]

theorem perfect :
    ∃ F : AlgebraOf φ →ₗ[K] Module.Dual K (AlgebraOf φ), Function.Injective F ∧
      ∀ u v, F (proj (radical φ) u) (proj (radical φ) v) = φ (u*v) := by
  let P := (proj (radical φ)).toLinearMap
  have e : ker P ≤ ker φ := by
    rw [show ker P = _ from ker_proj _]
    exact fun _ a => mem_ker.mpr (vanishes _ a)
  obtain ⟨l,h⟩ := EPI.Quartet.Conic.descend P φ e
  have x (u v) : form l (proj (radical φ) u) (proj (radical φ) v) = φ (u*v) := by
    change l (proj (radical φ) u * proj (radical φ) v) = _
    rw [← map_mul]
    exact h _
  refine ⟨form l,?_,x⟩
  rw [← ker_eq_bot]
  apply eq_bot_iff.mpr
  intro y r
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (radical φ) y
  apply (proj_zero _).mpr
  intro v
  rw [← x,mem_ker.mp r]
  rfl

def imageOf (A : Ideal (R K)) (U : Submodule K (R K)) := U.map (proj A).toLinearMap

theorem orthogonal [Module.Finite K (AlgebraOf φ)] (U V : Submodule K (R K))
    (p : ∀ u ∈ U, ∀ v ∈ V, φ (u*v) = 0) :
    finrank K (imageOf (radical φ) U) + finrank K (imageOf (radical φ) V) ≤
      colength (radical φ) := by
  obtain ⟨F,h,x⟩ := perfect φ
  have e : (imageOf (radical φ) U).map F ≤ (imageOf (radical φ) V).dualAnnihilator := by
    rintro _ ⟨_,⟨u,a,rfl⟩,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨v,b,rfl⟩
    exact (x u v).trans (p u a v b)
  have z := Submodule.finrank_mono e
  rw [← (Submodule.equivMapOfInjective _ h _).finrank_eq] at z
  rw [add_comm]
  exact (Nat.add_le_add_left z _).trans_eq
    (Subspace.finrank_add_finrank_dualAnnihilator_eq _)

end
end EPI.Adjoint
