import EPI.ActualMarked

/-! The filtration is imposed on the image in the structure sheaf.
It makes sense before injectivity of the ordered marking is assumed. -/
open AlgebraicGeometry CategoryTheory Module LinearMap
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false

namespace EPI.SheafSection
variable {X : Scheme} {A K : Type*} [CommRing A] [Field K] [Algebra K A]
  (J : X.IdealSheafData) (a : A →+* Γ(X, ⊤)) (V : Submodule K A)

def filtered : letI := scalars J a K
    Submodule K Γ(J.sheaf, ⊤) := by
  letI := scalars J a K
  refine
    { carrier := {s | ∃ f ∈ V, a f = Scheme.Modules.Hom.app J.sheafι ⊤ s}
      zero_mem' := ⟨0,V.zero_mem,(map_zero a).trans (map_zero _).symm⟩
      add_mem' := ?_
      smul_mem' := ?_ }
  · rintro s t ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    exact ⟨f+g,V.add_mem hf hg,by rw [map_add,ef,eg,map_add]; rfl⟩
  · rintro c s ⟨f,hf,ef⟩
    refine ⟨c • f,V.smul_mem c hf,?_⟩
    rw [Algebra.smul_def,map_mul,ef]
    rfl

end EPI.SheafSection

namespace EPI.MarkedCenter
open BiranII EPIOneMarkedRees EPI.ChartExtension EPI.PolynomialJet MvPolynomial
variable {K ι : Type*} [Field K] (n : ι → ℕ) (p : ι → K × K) (D : ℕ)

abbrev boundedSections := SheafSection.filtered (sheaf n p) (coefficient (center p))
  (restrictTotalDegree (Fin 2) K D)

theorem mem_boundedSections (s : Γ((sheaf n p).sheaf, ⊤)) :
    s ∈ boundedSections n p D ↔ ∃ f : R K, f.totalDegree ≤ D ∧
      coefficient (center p) f = Scheme.Modules.Hom.app (sheaf n p).sheafι ⊤ s := by
  change (∃ f ∈ restrictTotalDegree (Fin 2) K D, _) ↔ _
  simp only [mem_restrictTotalDegree]

def inclusion : system n p D →ₗ[K] (intersection n p).restrictScalars K :=
  Submodule.inclusion fun f hf => Ideal.mem_iInf.mpr ((mem_system n p D f).mp hf).2

variable [Fintype ι] (hp : Function.Injective p)

def toGlobal :
    letI := SheafSection.scalars (sheaf n p) (coefficient (center p)) K
    system n p D →ₗ[K] Γ((sheaf n p).sheaf, ⊤) := by
  letI := SheafSection.scalars (sheaf n p) (coefficient (center p)) K
  exact (sheafEquiv n p hp).toLinearMap.comp (inclusion n p D)

theorem toGlobal_apply (f : system n p D) :
    Scheme.Modules.Hom.app (sheaf n p).sheafι ⊤ (toGlobal n p D hp f) =
      coefficient (center p) f.val := rfl

theorem image :
    letI := SheafSection.scalars (sheaf n p) (coefficient (center p)) K
    range (toGlobal n p D hp) = boundedSections n p D := by
  let := SheafSection.scalars (sheaf n p) (coefficient (center p)) K
  ext s
  rw [mem_boundedSections]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨_,((mem_system n p D _).mp f.property).1,rfl⟩
  · rintro ⟨f,hf,he⟩
    have h : coefficient (center p) f ∈ (sheaf n p).sections ⊤ :=
      he.symm ▸ (sheaf n p).sheafι_app_mem ⊤ s
    have h' := (coefficient_iff n p hp f).mp h
    exact ⟨⟨f,(mem_system n p D _).mpr ⟨hf,Ideal.mem_iInf.mp h'⟩⟩,
      (sheaf n p).sheafι_app_injective _ he⟩

def boundedEquiv : letI := SheafSection.scalars (sheaf n p) (coefficient (center p)) K
    ker (atSites n p (D+1)) ≃ₗ[K] boundedSections n p D := by
  letI := SheafSection.scalars (sheaf n p) (coefficient (center p)) K
  have h : Function.Injective (toGlobal n p D hp) := by
    intro f g e
    apply Subtype.ext
    apply (center_bijective p).1
    exact congrArg (Scheme.Modules.Hom.app (sheaf n p).sheafι ⊤) e
  exact (systemEquiv n p D).trans ((LinearEquiv.ofInjective _ h).trans
    (LinearEquiv.ofEq _ _ (image n p D hp)))

theorem boundedEquiv_apply (c : ker (atSites n p (D+1))) :
    Scheme.Modules.Hom.app (sheaf n p).sheafι ⊤ (boundedEquiv n p D hp c).val =
      coefficient (center p) (polynomial K (D+1) c.val) := rfl

include hp in
theorem bounded_dimension :
    letI := SheafSection.scalars (sheaf n p) (coefficient (center p)) K
    finrank K (boundedSections n p D) = planeDim n p (D+1) :=
  (boundedEquiv n p D hp).finrank_eq.symm

end EPI.MarkedCenter
end
