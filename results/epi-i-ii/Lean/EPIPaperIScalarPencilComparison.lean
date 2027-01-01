import EPIPaperIScalarFullPencil

/-! Recover the order of the fixed factor from one-sided containment of the actual pencil in the period pencil. -/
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
local notation "PS" => PowerSeries S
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
open Module LinearMap
open EPI.Elliptic.TateLine
variable {v : Fˣ} {E : InvertibleSheaf X} {hq : ‖(q:F)‖ < 1}


include b h a hI hM in
theorem LineAtlas.read_order (f : LineFrame E.obj c.domain)
    (k : E.eulerDegree K = 1) (y : Γ(E.obj,⊤))
    (i : ℕ) (l : i ≤ 1) (o : AtOrder i (c.expand f y))
    (σ : PS ≃ₐ[S] PS) (t : PSˣ) {V : Submodule S (PowerSeries S)}
    (n : finrank S V = 2) (r : ∃ b ∈ V, IsUnit b) {w : PS}
    (j : ∀ z, ThroughSection E (powerLine M 3) y z →
      ∃ v ∈ V, t.val * (discUnits σ).base K (c.originRead z) = w*v) : AtOrder i w := by
  let R := LineBundleClass.mk (powerLine M 3) / LineBundleClass.mk E
  obtain ⟨J,e⟩ := LineBundleClass.mk_surjective R
  have g : LineBundleClass.mk E * LineBundleClass.mk J = LineBundleClass.mk (powerLine M 3) := by
    rw [e,mul_comm];exact div_mul_cancel _ _
  have d : J.eulerDegree K = 2 := by
    have b₀ := congrArg (LineBundleClass.eulerDegree K) g
    rw [LineBundleClass.eulerDegree_mul_of_smooth,LineBundleClass.eulerDegree_mk,
      LineBundleClass.eulerDegree_mk,LineBundleClass.eulerDegree_mk,k,cubic_degree hM] at b₀
    omega
  obtain ⟨u⟩ := quotient_frame (H:=E) (J:=powerLine M 3) (R:=J) f (c.d.powLine 3) g
  obtain ⟨m,p⟩ := c.pencil_input b h D a hI S (H:=J) u d
  obtain ⟨a',ha,z⟩ := c.through_read (E:=E) (J:=J) (H:=powerLine M 3)
    (c.d.powLine 3) f u g y
  have k₀ := ((discUnits σ).base_order o l).unit_mul
    (t.isUnit.mul (ha.map ((discUnits σ).base K)))
  apply pencil_generators (c.expand u) σ k₀ m n p r
  intro x
  obtain ⟨y',h',e'⟩ := z x
  obtain ⟨v,hv,b'⟩ := j y' h'
  refine ⟨v,hv,?_⟩
  rw [← b',originRead,e',map_mul ((discUnits σ).base K),map_mul ((discUnits σ).base K),
    mul_assoc,mul_assoc]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
