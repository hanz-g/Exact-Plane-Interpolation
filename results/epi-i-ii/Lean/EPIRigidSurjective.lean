import EPIActualSurfaceScalars
import EPITransportEquation

/-! For a rigid central section, extending it in any identification gives
surjectivity. Only scalars of the ground field must lift. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] {L : X.Modules} {N : Y.Modules}

theorem extends_all (j : X ⟶ Y) (e : L ≅ (pullback j).obj N)
    (C : Realized K L)
    (lift : ∀ a : K, ∃ b : Γ(Y,⊤), j.appTop b = baseRingToGlobalSections K X a)
    (h : ∃ r : Γ(N,⊤), j.pullbackSections N ⊤ r =
      ((pullback j).obj N).unitHomEquivTop (C.equationArrow ≫ e.hom)) :
    Function.Surjective (j.pullbackSections N ⊤) := by
  obtain ⟨r,hr⟩ := h
  have g : j.pullbackSections N ⊤ r = e.hom.app ⊤ C.section₀ := by
    rw [hr,unitHomEquivTop_comp]
    exact congrArg (e.hom.app ⊤) (L.unitHomEquivTop.apply_symm_apply _)
  intro s
  have u := (finrank_eq_one_iff_of_ne_zero C.section₀ C.nz).mp C.rank
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (show e.inv.app ⊤ s ∈ Submodule.span K {C.section₀} from u.symm ▸ Submodule.mem_top)
  obtain ⟨b,hb⟩ := lift a
  refine ⟨b • r, (pullTop_smul j N r b).trans ?_⟩
  rw [hb,pullTop,g]
  refine (e.hom.app_smul (baseRingToGlobalSections K X a) C.section₀).symm.trans ?_
  refine (congrArg (e.hom.app ⊤) ha).trans ?_
  exact congrArg (fun l : (pullback j).obj N ⟶ (pullback j).obj N => l.app ⊤ s) e.inv_hom_id

end
end EPI.Incidence.Coble.Hartogs
