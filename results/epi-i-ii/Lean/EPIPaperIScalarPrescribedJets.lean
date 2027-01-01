import EPIPaperIScalarVanishingSubspace

/-! Any jet shorter than the degree of the line is realized by an actual section on the smooth genus-one component, in the chosen chart and frame. -/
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


include b h a hI in
theorem LineAtlas.prescribe (g : LineFrame H.obj c.domain)
    (k : (r:ℤ) < H.eulerDegree K) (v : Fin r → K) :
    ∃ z : Γ(H.obj,⊤), ∀ i : Fin r, PowerSeries.coeff i.val (c.expand g z) = v i := by
  let E : Γ(H.obj,⊤) →ₗ[K] (Fin r → K) :=
    LinearMap.pi fun i => (PowerSeries.coeff i.val).comp (c.expand g)
  have l : (finrank K Γ(H.obj,⊤) : ℤ) = H.eulerDegree K := by
    have w := line_rank b h H rfl (by omega)
    omega
  let _ : Module.Finite K Γ(H.obj,⊤) := Module.finite_of_finrank_pos (by omega)
  have t := c.vanishing_bound b h D a hI (H:=H) g k E.ker (by
    intro z hv
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    exact congrFun (show E z = 0 from hv) ⟨i,hi⟩)
  have j := E.finrank_range_add_finrank_ker
  have p := E.range.finrank_le
  have w : finrank K (Fin r → K) = r := by rw [Module.finrank_pi,Fintype.card_fin]
  have u : E.range = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  obtain ⟨z,e⟩ := LinearMap.range_eq_top.mp u v
  exact ⟨z,fun i => congrFun e i⟩

include b h a hI in
theorem LineAtlas.exact_order (g : LineFrame H.obj c.domain) (k : (r:ℤ)+1 < H.eulerDegree K) :
    ∃ z : Γ(H.obj,⊤), AtOrder r (c.expand g z) := by
  obtain ⟨z,e⟩ := c.prescribe b h D a hI (H:=H) g (r:=r+1) (by omega)
    (fun i => if i.val = r then 1 else 0)
  refine ⟨z,order_of_dvd (PowerSeries.X_pow_dvd_iff.mpr fun i l => ?_) fun f => ?_⟩
  · exact (e ⟨i,by omega⟩).trans (ite_eq_right l.ne)
  have m := PowerSeries.X_pow_dvd_iff.mp f r (Nat.lt_succ_self r)
  have q := e ⟨r,Nat.lt_succ_self r⟩
  simp [m] at q

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
