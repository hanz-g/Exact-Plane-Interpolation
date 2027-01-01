import EPIEllipticTateLineOrbitMultiplicity

/-! Incidence alone, tested on original lines, also recovers coincidence of the crossing and the extra point. Only one direction is required. -/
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


variable {c} (g : c.TateModel S hq p) {G : LineBundleClass X}

def LineAtlas.TateModel.Incides (G : LineBundleClass X) (v : Fˣ) : Prop :=
  ∃ (E : InvertibleSheaf X) (_f : LineFrame E.obj c.domain) (y : Γ(E.obj,⊤)),
    LineBundleClass.mk E = G ∧ E.eulerDegree K = 1 ∧ y ≠ 0 ∧
    ∀ z, ThroughSection E (powerLine M 3) y z → Incident q v (g.a z) (g.b z) (g.d z)

include b h a hI hM in
theorem LineAtlas.TateModel.mark_of_incides (hp : cl q p ≠ 1)
    (w : g.Incides G v) : g.Mark G v := by
  obtain ⟨E,f,y,j,k,l,e⟩ := w
  obtain ⟨i,t,o⟩ := c.mark_order D a hI (E:=E) f k y l
  refine ⟨E,f,y,i,j,k,t,o,?_,e⟩
  obtain ⟨r⟩ := plane_coordinates hq
  obtain ⟨σ,T,u⟩ := r.match_disc (mt (QuotientGroup.eq_one_iff _).mpr hp) g.disc
  have q₀ := whole_rank hq S (by decide : 0 < 2) p ((-1) / (-v⁻¹))
  have p₀ := whole_unit hq S (le_rfl : 2 ≤ 2) p ((-1) / (-v⁻¹))
  apply orbit_test (hq:=hq) (S:=S) t
  apply c.read_order b h D a hI hM (E:=E) f k y i t o σ T q₀ p₀
  intro z d
  change ∃ z' ∈ _, T.val * σ (PowerSeries.map (algebraMap K S) (c.originRead z)) = _ * z'
  rw [g.read,u]
  exact r.point_line _ _ _ _ _ (r.incident (e z d))

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
