import EPIPaperIScalarZeroAtMark

/-! A point at which the degree-one section vanishes is enough to impose the same marked value on the entire pencil. -/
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
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
open Module
open EPI.Elliptic.MarkedCubic
variable {E H J : InvertibleSheaf X}
open Branch Lift
variable (p : RationalSection K I) [IsSeparated (X ↘ Spec (.of K))]
    {t : Γ(E.obj,⊤)}
local notation "ξ" => p.x (IsLocalRing.closedPoint K)
open TauCeti.AlgebraicGeometry
variable {f : LineFrame H.obj U} {n : Mark K} {v : Fin 3 → Γ(H.obj,⊤)}

variable {p}
theorem ReadsMark.to_fibre {u : (I.support : Set X) ⊆ U}
    (g : ReadsMark p u f v n) (nt : t ≠ 0) (ht : ξ ∉ E.obj.nonvanishingLocus t) :
    MarkedFibre K v E n := by
  obtain ⟨V,i,w,b,k⟩ := local_zero_at_mark p ht
    (show ξ ∈ U from p.full u (Opens.mem_top _))
  exact ⟨V,f.restrict (homOfLE i),b,p.residue w,t,nt,k,g.change w _⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
