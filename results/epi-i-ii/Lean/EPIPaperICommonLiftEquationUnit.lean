import EPIPaperICommonLiftLocalEquation

/-! The rank-one hypothesis determines the simultaneous slice equation up to a single nonzero scalar. It does not depend on the ambient chart. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow EPI.ExtRow.Thickening BiranII.NativeClosedLineDiagram
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPI.ActualNormalConnecting.LineExtension
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {M : X.Modules} (C : Realized K M)
  {Y : Scheme.{u}} (j : X ⟶ Y) {ε : Γ(Y,⊤)}
  (T : Thickening ε (Thickening.central j)) (N : InvertibleSheaf Y) (e : M ≅ (pullback j).obj N.obj)
  (hp : T.p = Thickening.quotient j)



variable (d : M ≅ (pullback j).obj N.obj)

theorem equation_unit :
    ∃ a : K, a ≠ 0 ∧ e.hom.app ⊤ C.section₀ =
      baseRingToGlobalSections K X a • d.hom.app ⊤ C.section₀ := by
  let s := e.hom.app ⊤ C.section₀
  have u := (finrank_eq_one_iff_of_ne_zero C.section₀ C.nz).mp C.rank
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (show d.inv.app ⊤ s ∈ Submodule.span K {C.section₀} from u.symm ▸ Submodule.mem_top)
  refine ⟨a,?_,?_⟩
  · intro t
    have m : d.inv.app ⊤ s = 0 := ha.symm.trans (by rw [t,zero_smul])
    have q : s = 0 := (ConcreteCategory.bijective_of_isIso (d.inv.app ⊤)).injective
      (m.trans (_root_.map_zero (d.inv.app ⊤).hom).symm)
    exact C.nz ((ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).injective
      (q.trans (_root_.map_zero (e.hom.app ⊤).hom).symm))
  · symm
    refine (d.hom.app_smul (baseRingToGlobalSections K X a) C.section₀).symm.trans ?_
    refine (congrArg (d.hom.app ⊤) ha).trans ?_
    exact congrArg (fun f : (pullback j).obj N.obj ⟶ (pullback j).obj N.obj =>
      f.app ⊤ s) d.inv_hom_id

end
end EPI.Incidence.Coble.TwoWeights.Lift
