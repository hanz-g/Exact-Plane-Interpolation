import EPIPaperICommonCoarseHorizontalTwists

/-! I, §7.5. Coefficients of the rank-two extension and its two generic line bundles. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. The sheaf of local homomorphisms for the rank-two extension. Its character is forced by the determinant and the auxiliary ideal. -/
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
    {f : formalRing (X.presheaf.stalk x) →+* SpecialChart K}
    {p q : formalRing (X.presheaf.stalk x)} {m j : ℕ} {ξ : K}
    (s : Uniformization (localBase π x) f p q m) (h : IsPrimitiveRoot ξ m)
    {a b : ℤ}
attribute [local instance] weightModule

variable [IsLocallyNoetherian X]

theorem twisted_ideal (L : InvertibleSheaf X) {I : X.IdealSheafData}
    (e : Descent.AtNode s h j I) (hj : j < m) :
    Nonempty (Chart s h (product L.obj I.sheaf) (j:ℤ)) := by
  have := isFinitePresentation_of_isInvertible L.obj
  have := finite_ideal I
  exact ⟨reindex s h (zero_add (j:ℤ))
    (productChart s h (lineChart s h L) (idealChart s h e hj))⟩

/-- Coefficient sheaf for an extension of M A by A⁻¹. -/
def classes (A M : X.Modules) : X.Modules :=
  homSheaf (product A M) (dualOf A)

variable {A : X.Modules}

theorem finite_classes [A.IsFinitePresentation] [M.IsFinitePresentation] :
    (classes A M).IsFinitePresentation := by
  have := finite_dual A
  have := finite_product A M
  exact finite_hom _ _

omit [IsLocallyNoetherian X] in
theorem regular_classes (A M : X.Modules) : Regular (classes A M) :=
  (regular_dual A).hom _

def classes_chart [A.IsFinitePresentation] [M.IsFinitePresentation]
    (v : Chart s h A a) (z : Chart s h M b) :
    Chart s h (classes A M) (-b - 2*a) :=
  let _ := finite_dual A
  let _ := finite_product A M
  reindex s h (show -a - (a+b) = -b-2*a by ring)
    (homChart s h (productChart s h v z) (dualChart s h v))
end

section
/-! I, §7.5. Subline, quotient, exact determinant and coefficient class on the generic curve. -/
open LineBundleClass
variable [IsLocallyNoetherian X] {A : X.Modules} [A.IsFinitePresentation]
    {γ : Y ⟶ X} [Flat γ] {L C : LineBundleClass Y}

theorem Along.classes [M.IsFinitePresentation] (z : Along γ A L) (v : Along γ M C) :
    Along γ (Coarse.classes A M) (C⁻¹ * (L^2)⁻¹) := by
  have := finite_product A M
  have k := (z.prod v).hom z.dual
  rw [mul_inv_rev,mul_assoc,← pow_two,inv_pow] at k
  exact k

/-- The actual quotient and subline on the generic curve with the
prescribed determinant. The data also specify the source and target
of the lifted off-diagonal map. -/
theorem Along.extension_lines (z : Along γ A L) {M₀ : InvertibleSheaf Y}
    (v : Along γ M (mk M₀)) :
    ∃ D Q : InvertibleSheaf Y,
      Nonempty ((Scheme.Modules.pullback γ).obj (dualOf A) ≅ D.obj) ∧
      Nonempty ((Scheme.Modules.pullback γ).obj (product A M) ≅ Q.obj) ∧
      Nonempty (D.obj ⊗ Q.obj ≅ M₀.obj) := by
  obtain ⟨D,u,k⟩ := z.dual
  obtain ⟨Q,f,l⟩ := z.prod v
  have t : mk (D.tensorProduct Q) = mk M₀ := by
    rw [mk_tensorProduct,k,l,inv_mul_cancel_left]
  exact ⟨D,Q,u,f,⟨(InvertibleSheaf.tensorProductObjIso D Q).symm ≪≫
    (mk_eq_mk_iff.mp t).some⟩⟩
end

end
end EPI.FastChain.Coarse
