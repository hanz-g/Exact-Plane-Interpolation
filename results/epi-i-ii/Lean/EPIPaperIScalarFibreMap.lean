import EPIPaperIScalarTestOneGenerator

/-! The value of the projected line modulo the Cartier ideal is detected by its fibre map on the trace alone. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {V W T D : X.Modules} {U O : X.Opens} {m : ℕ}
variable {M L P : InvertibleSheaf X}

open TopologicalSpace
variable {Y : Scheme.{u}} {F : Y.Modules} {I : X.IdealSheafData}


theorem pull_ideal_zero [QuasiSeparatedSpace X] (I : X.IdealSheafData) (a : IsAffineOpen U)
    (T : X.Modules) (s : Γ(T,U)) {r : Γ(X,U)} (h : r ∈ I.ideal ⟨U,a⟩) :
    ((pullbackPushforwardAdjunction I.subschemeι).unit.app T).app U (r • s) = 0 := by
  have e : r ∈ I.subschemeι.ker.ideal ⟨U,a⟩ := by rw [I.ker_subschemeι];exact h
  rw [Scheme.Hom.ker_apply,RingHom.mem_ker] at e
  change I.subschemeι.pullbackSections T U (r • s) = 0
  rw [LinearMap.map_smulₛₗ,e,zero_smul]

theorem fibre_test (d : I.IsEffectiveCartier) (a : IsAffineOpen U)
    (p : (I.support : Set X) ⊆ U) (e : LineFrame T U)
    (g : T ⟶ ExtRow.pointQuotient d)
    (s : Γ(d.toInvertibleSheaf.dual.obj,U)) {r : Γ(X,U)}
    (z : r ∈ I.ideal ⟨U,a⟩) [QuasiSeparatedSpace X]
    (h : g.app U e.section₀ = (ExtRow.pointRow d).p.app U (r • s)) : g = 0 := by
  let L := d.toInvertibleSheaf.dual.obj
  let f := I.tensorPushforwardSubschemeHom L
  have : IsIso f := I.isIso_tensorPushforwardSubschemeHom
    ((InvertibleSheaf.toFiniteLocallyFree X).obj d.toInvertibleSheaf.dual)
  apply (cancel_mono f).mp
  rw [Limits.zero_comp]
  apply push_frame_zero I.subschemeι (by rw [I.range_subschemeι];exact p) e
  change f.app U (g.app U e.section₀) = 0
  rw [h]
  change ((ExtRow.pointRow d).p ≫ f).app U (r • s) = 0
  have t : (ExtRow.pointRow d).p ≫ f =
      (pullbackPushforwardAdjunction I.subschemeι).unit.app L := by
    rw [← I.tensorPushforwardSubschemeHom_unit,← Category.assoc]
    rfl
  rw [t]
  exact pull_ideal_zero I a L s z

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
