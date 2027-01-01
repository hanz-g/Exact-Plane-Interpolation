import EPIPaperIScalarCubicReading

/-! Dividing a pencil of lines through a matched point recovers the residual quadratic system at precision eleven. The same formula covers a point coinciding with the crossing. -/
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

variable {U : X.Opens} {T : X.Modules}

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}
variable {F : Type*} [NormedField F] [CompleteSpace F] [CharZero F] [IsUltrametricDist F]
    [Algebra F S] {q p A B : Fˣ} {G R : LineBundleClass X} (u : FrameUnits S)
variable {c u} (hq : ‖(q:F)‖ < 1)
variable [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [IsIntegral X] (r : c.HasRankAtEleven u) {e : ℕ}
variable (l : c.CubicReading u q p)
    (hM : M.eulerDegree K = 1) {E : InvertibleSheaf X}

include hq r hM in
theorem LineAtlas.CubicReading.pencil (m : l.AtPoint G B) :
    c.ClassImage u q p (LineBundleClass.mk M ^ 3 / G) ((-1)^3/B) 2 := by
  obtain ⟨E,f,s,b,i,h,k,j,o,_,t,y⟩ := m
  let H := powerLine M 3
  obtain ⟨J,v⟩ := LineBundleClass.mk_surjective (LineBundleClass.mk M ^ 3 / G)
  have w : LineBundleClass.mk E * LineBundleClass.mk J = LineBundleClass.mk H := by
    rw [h,v,mul_comm,div_mul_cancel,powerLine_class]
  obtain ⟨g⟩ := quotient_frame (H:=E) (J:=H) (R:=J) f (c.d.powLine 3) w
  obtain ⟨a,ha,x⟩ := c.through_read (E:=E) (J:=J) (H:=H) (c.d.powLine 3) f g w s
  have e : LineBundleClass.eulerDegree K (LineBundleClass.mk M^3/G) = 2 := by
    have z := congrArg (LineBundleClass.eulerDegree K) w
    rw [LineBundleClass.eulerDegree_mul_of_smooth,LineBundleClass.eulerDegree_mk,
      LineBundleClass.eulerDegree_mk K H,k,cubic_degree hM,v] at z
    omega
  have a₀ := (u.base_order o j).unit_mul (l.scale.isUnit.mul (ha.map (u.base K)))
  have q₀ := pencil_jet (φ:=u.φ) (V:=whole S q p ((-1)^3/B) 2) (c.expand g) j a₀ t
  apply Exists.elim (q₀ ?_) (fun d g₀ =>
    LineAtlas.class_image (H:=J) hq r g v e (by decide) (by decide) d g₀)
  intro z
  obtain ⟨x',h',k'⟩ := x z
  obtain ⟨b',u',l'⟩ := y x' h'
  have e' := l.jets x'
  rw [originRead,k',map_mul (u.base K),map_mul (u.base K),l'] at e'
  exact ⟨b',u',by simpa only [FrameUnits.base,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,mul_assoc] using e'⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
