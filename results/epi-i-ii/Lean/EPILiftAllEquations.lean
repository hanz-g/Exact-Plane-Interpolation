import EPIEquationChange
import EPIPaperIOrdinarySections

/-! Surjectivity of restriction on an ordinary marked first-order surface
is equivalent to liftability of every central plane equation. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open ProjectiveMarks BlowCenter BlowBase AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {v : Ten → K × K} (w : Motion K)

theorem coordinates_residue (v : Ten → K × K) (w : Motion K) :
    PlaneBase.change (residue K) (coordinates (movingSites v w)) = coordinates v := by
  funext j i
  fin_cases i <;> rfl

theorem lift_sections (e : Function.Injective v)
    (j : Surface (coordinates v) ⟶ Surface (coordinates (movingSites v w)))
    (p : down (coordinates v) ≫ planeMap (residue K) =
      j ≫ down (coordinates (movingSites v w))) (a : Div) :
    Function.Surjective (j.pullbackSections (strict (movingSites v w) a) ⊤) ↔
      ∀ f ∈ sections v a, Normal.Lift v a f w := by
  obtain ⟨k,u⟩ := change_read (residue K) (separate_motion e w) (separate e) j p
    (coordinates_residue v w) a
  constructor
  · intro h f hf
    let s := (planeEquiv e a).symm ⟨f,hf⟩
    obtain ⟨r,hr⟩ := h (k.hom.app ⊤ s)
    let F := polynomial (separate_motion e w) a r
    apply PlaneLift.lift
    refine ⟨F.val,(MvPolynomial.mem_restrictTotalDegree _ _ _).mp F.property,?_,
      polynomial_tests (separate_motion e w) a r⟩
    have l : k.inv.app ⊤ (pullTop j (strict (movingSites v w) a) r) = s := by
      unfold pullTop
      rw [hr]
      exact congrArg (fun g : strict v a ⟶ strict v a => g.app ⊤ s) k.hom_inv_id
    have r' := (u r).symm
    rw [l] at r'
    exact r'.trans (congrArg Subtype.val ((planeEquiv e a).apply_symm_apply ⟨f,hf⟩))
  intro h z
  let s := k.inv.app ⊤ z
  let P := planeEquiv e a s
  obtain ⟨F,l,m,t⟩ := (plane_lift_iff P.property).mpr (h P.val P.property)
  obtain ⟨r,b⟩ := polynomial_onto (separate_motion e w) a
    ⟨F,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr l⟩ t
  have q := u r
  rw [b] at q
  have v₀ := polynomial_inj (separate e) a
    (show polynomial (separate e) a (k.inv.app ⊤ (pullTop j _ r)) =
      polynomial (separate e) a s from Subtype.ext (q.trans m))
  refine ⟨r,?_⟩
  have back (y : Γ((pullback j).obj (strict (movingSites v w) a),⊤)) :
      k.hom.app ⊤ (k.inv.app ⊤ y) = y :=
    congrArg (fun l : (pullback j).obj (strict (movingSites v w) a) ⟶
      (pullback j).obj (strict (movingSites v w) a) => l.app ⊤ y) k.inv_hom_id
  exact (back _).symm.trans ((congrArg (k.hom.app ⊤) v₀).trans (back _))

end
end EPI.Incidence.Coble.Hartogs
