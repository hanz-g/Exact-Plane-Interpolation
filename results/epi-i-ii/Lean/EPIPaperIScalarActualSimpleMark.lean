import EPIPaperIScalarIncludedMark

/-! In a chart with the actual Cartier ideal, the degree-one line dual to that ideal has a global section of order exactly one. No point or parameter is chosen on a different curve. -/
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
open CurveEuler (HasGenus)
variable (u : FrameUnits S)
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [QuasiSeparatedSpace X]
    {s : Copies.SpecOf K ⟶ X}
    (b : s ≫ X ↘ Spec (.of K) = 𝟙 _) (h : HasGenus (X ↘ Spec (.of K)) 1)
    (D : I.IsEffectiveCartier) (a : c.Simple) (hI : D.toInvertibleSheaf.eulerDegree K = -1)
    (hP : P.eulerDegree K = 1) (hM : M.eulerDegree K = 1) (hL : L.eulerDegree K = -(x:ℤ))
variable {F : Type*} [NormedField F] [CompleteSpace F] [CharZero F] [IsUltrametricDist F]
    [Algebra F S] {q p A : Fˣ}
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}

open TauCeti.AlgebraicGeometry.LineBundleClass (mk)

include a hI in
theorem LineAtlas.degree_one_order (g : LineFrame H.obj c.domain)
    (w : H.eulerDegree K = 1) (s : Γ(H.obj,⊤)) (v : s ≠ 0) :
    ¬ X₀^2 ∣ c.expand g s := by
  intro f
  apply v
  obtain ⟨y,e⟩ := a.parameter
  refine frame_order (K:=K) (L:=H) (r:=2) D a.supported c.affine g s
    (a.simple.reflect (fun _ j => c.t.trace c.b c.affine j) e f) ?_
  rw [hI,w];norm_num

include a hI hP in
theorem LineAtlas.simple_mark (k : LineBundleClass.mk P * LineBundleClass.mk D.toInvertibleSheaf = 1) :
    ∃ s : Γ(P.obj,⊤), AtOrder 1 (c.expand c.p s) := by
  obtain ⟨z,w⟩ := dual_section D k
  let s := (includeIdeal P.obj I).app ⊤ z
  exact ⟨s,order_of_dvd (by rw [pow_one];exact c.included_at_mark (H:=P) c.p z)
    (c.degree_one_order D a hI (H:=P) c.p hP s (included_nonzero (H:=P) z w))⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
