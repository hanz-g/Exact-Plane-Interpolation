import EPIEllipticMarkedChartPointOrder

/-! The canonical included section of the dual Cartier line is nonzero and vanishes in the marked chart. The argument uses the actual ideal inclusion on global sections. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
local notation "X₀" => PowerSeries.X
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}

open TauCeti.AlgebraicGeometry.LineBundleClass (mk)

theorem LineAtlas.included_at_mark [QuasiSeparatedSpace X] (f : LineFrame H.obj c.domain) (z : Γ(H.obj ⊗ I.sheaf,⊤)) :
    X₀ ∣ c.expand f ((includeIdeal H.obj I).app ⊤ z) := by
  apply c.t.trace c.b c.affine
  rw [LineFrame.read,← Hom.naturality_apply]
  exact ideal_read I c.affine f.synthesis.symm.toLinearMap _

theorem included_nonzero (z : Γ(H.obj ⊗ I.sheaf,⊤)) (w : z ≠ 0) :
    (includeIdeal H.obj I).app ⊤ z ≠ 0 := by
  intro l
  have h := lift_ideal I (vector H) 0 (by rw [map_zero])
  exact w (h.unique l (map_zero ((sectionsFunctor ⊤).map (includeIdeal H.obj I)).hom))

theorem dual_section [IsIntegral X] (D : I.IsEffectiveCartier)
    (h : mk P * mk D.toInvertibleSheaf = 1) :
    ∃ z : Γ(P.obj ⊗ I.sheaf,⊤), z ≠ 0 := by
  have r : mk (P ⊗ D.toInvertibleSheaf) = mk (InvertibleSheaf.trivial X) := by
    rw [LineBundleClass.mk_tensorObj,h,LineBundleClass.mk_trivial]
  obtain ⟨f⟩ := LineBundleClass.mk_eq_mk_iff.mp r
  let g := (f ≪≫ InvertibleSheaf.trivialObjIsoUnit X).symm
  have j := (ModuleCat.mono_iff_injective _).mp ((sectionsFunctor ⊤).map_mono g.hom)
  refine ⟨g.hom.app ⊤ (1 : Γ(X,⊤)),fun e => ?_⟩
  exact (one_ne_zero : (1 : Γ(X,⊤)) ≠ 0)
    (j (e.trans (map_zero ((sectionsFunctor ⊤).map g.hom).hom).symm))

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
