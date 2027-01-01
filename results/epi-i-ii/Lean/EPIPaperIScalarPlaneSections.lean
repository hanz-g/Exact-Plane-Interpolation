import EPIPaperIScalarOriginalMarkedEquation

/-! The two degree-one classes automatically supply the marked sections. Express the residual class by the degree-one scalar line to reuse its actual local frame. -/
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


omit [QuasiSeparatedSpace X] in
include b h in
theorem degree_one_nonzero (k : E.eulerDegree K = 1) : ∃ z : Γ(E.obj,⊤), z ≠ 0 := by
  have j := line_rank b h E k (by decide)
  have n : 0 < finrank K Γ(E.obj,⊤) := by omega
  let _ := Module.finite_of_finrank_pos n
  exact Module.finrank_pos_iff_exists_ne_zero.mp n

variable {c}

include b h a hI hP hM hL in
theorem LineAtlas.EquationData.realize (g : c.EquationData S x hq p A)
    (hp : cl q p ≠ 1) : c.PeriodModel S x q p A := by
  let R := scalarLine P M L (x+1) 1
  have t : R.eulerDegree K = 1 := by
    have j := scalar_degree (m:=x+1) hP hM hL ⟨1,by omega⟩
    exact j.trans (by omega)
  have l : LineBundleClass.mk R = LineBundleClass.mk M *
      (LineBundleClass.mk L * LineBundleClass.mk P^x) := by
    rw [show R = scalarLine P M L (x+1) 1 from rfl,scalar_class,Nat.add_sub_cancel,pow_one]
    ac_rfl
  let f := g.model b h D a hI hM
  refine ⟨hq,f,?_,?_⟩
  · obtain ⟨y,n⟩ := degree_one_nonzero b h hM
    apply f.mark_of_incides b h D a hI hM hp
    refine ⟨M,c.d,y,rfl,hM,n,fun z w => ?_⟩
    change Incident q 1 (g.a z) (g.b z) (g.d z)
    rw [g.infinity y n z w]
    exact infinite_incident _ _
  obtain ⟨y,n⟩ := degree_one_nonzero b h t
  apply f.mark_of_incides b h D a hI hM hp
  exact ⟨R,scalarBasis c.p c.d c.l (x+1) 1,y,l,t,n,g.residual y n⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
