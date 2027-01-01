import EPIPaperIScalarWeierstrassPartners

/-! The two additional points have lifts 1 and the inverse normal multiplier. Equation and incidence imply all previous marked-plane hypotheses. -/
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


def LineAtlas.PeriodModel (S : Type*) [Field S] [Algebra K S] [Algebra F S]
    (x : ℕ) (q p A : Fˣ) : Prop :=
  ∃ (h : ‖(q:F)‖ < 1) (g : c.TateModel S h p),
    g.Mark (LineBundleClass.mk M) 1 ∧
    g.Mark (LineBundleClass.mk M * (LineBundleClass.mk L * LineBundleClass.mk P^x)) A⁻¹

variable {c}

theorem LineAtlas.PeriodModel.plane (e : c.PeriodModel S x q p A)
    (h : cl q p ≠ 1) : c.MarkedPlane S x q p A := by
  obtain ⟨hq,g,o,t⟩ := e
  obtain ⟨r⟩ := plane_coordinates hq
  obtain ⟨u,l,w⟩ := g.partners r (mt (QuotientGroup.eq_one_iff _).mpr h)
  have a := g.read_mark u r l w o
  have b := g.read_mark u r l w t
  rw [inv_one] at a
  rw [inv_inv] at b
  rw [LineAtlas.MarkedPlane,neg_mul,one_mul]
  exact ⟨u,l,a,b⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
