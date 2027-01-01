import EPIPaperIScalarWeierstrassModel

/-! Measuring all lines in one coordinate system yields the same partners for both incidences. The match is exact before truncation. -/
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
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}
variable {F : Type*} [NormedField F] [CompleteSpace F] [CharZero F] [IsUltrametricDist F]
    [Algebra F S] {q p A B : Fˣ} {G R : LineBundleClass X} (u : FrameUnits S)
variable {E : InvertibleSheaf X}
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
variable {hq : ‖(q:F)‖ < 1} {v : Fˣ}
variable {c} (g : c.TateModel S hq p) (r₀ : PlaneCoordinates q hq)


theorem LineAtlas.TateModel.partners (h : p ∉ Subgroup.zpowers q) :
    ∃ (w : FrameUnits S) (l : c.CubicReading w q p),
      ∀ z, l.partner z = r₀.line p (g.a z) (g.b z) (g.d z) := by
  obtain ⟨σ,t,e⟩ := r₀.match_disc h g.disc
  let L (z) := r₀.line p (g.a z) (g.b z) (g.d z)
  have m (z) : L z ∈ whole S q p ((-1)^3) 3 := by
    rw [show (-1:Fˣ)^3 = -1 by rw [pow_succ,pow_two,neg_mul_neg,one_mul,one_mul]]
    exact r₀.line_mem _ _ _ _
  have k (z) : t.val * (discUnits σ).base K (c.originRead z) = L z := by
    change t.val * σ (PowerSeries.map (algebraMap K S) (c.originRead z)) = _
    rw [g.read]
    exact e _ _ _
  exact ⟨discUnits σ,⟨t,L,m,fun z => congrArg (ProductTest.project S 12) (k z)⟩,fun _ => rfl⟩

theorem LineAtlas.TateModel.read_mark (l : c.CubicReading u q p)
    (e : ∀ z, l.partner z = r₀.line p (g.a z) (g.b z) (g.d z))
    (k : g.Mark G v) : l.AtPoint G (-v⁻¹) := by
  obtain ⟨E,f,s,i,a,b,t,n,j,w⟩ := k
  refine ⟨E,f,s,_,i,a,b,t,n,over_mem (hq:=hq) S (by decide) p (single q (-v⁻¹)),
    point_order S p v i t j,?_⟩
  intro z h
  rw [e,show (-1:Fˣ)^3 = -1 by rw [pow_succ,pow_two,neg_mul_neg,one_mul,one_mul]]
  exact r₀.point_line _ _ _ _ _ (r₀.incident (w z h))

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
