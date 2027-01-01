import EPIPaperIScalarLineAtlas

/-! Lift the user-specified quotient frame on the given affine, keeping all three line frames and the actual arc unchanged. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {V W T D : X.Modules} {U O : X.Opens} {m : ℕ}
variable {M L P : InvertibleSheaf X}

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar (pair pair_change pair_smul pair_add map_pair)
variable {j : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}
variable {C A : Chart j q L.obj}

variable (h : (ShortComplex.mk j q z).ShortExact)
    (g : V ⟶ P.obj)

variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData}

attribute [local instance] openAlgebra

open EPI.Elliptic.Scalar


theorem frame_ext {e e' : LineFrame T U} (v : e.section₀ = e'.section₀) : e = e' := by
  cases e
  cases e'
  cases v
  rfl

include h in
theorem LineAtlas.adapt (c : LineAtlas K I P M L) :
    ∃ B : Chart j q L.obj, ∃ b : c.t.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ B.domain,
      ∃ p : LineFrame P.obj B.domain, ∀ n : ℕ, scalarRead c.t B b p n = c.rows n := by
  obtain ⟨s,l⟩ := (shortExact_map_sectionsFunctor h c.affine).moduleCat_surjective_g c.d.section₀
  obtain ⟨r,u,e⟩ := adapted h c.affine (unitFrame _) c.d s l
  let B : Chart j q L.obj := ⟨c.domain,c.affine,r,u,c.l⟩
  have a : B.upper (M:=M) = c.d :=
    frame_ext (B.upper_eq.symm.trans ((congrArg (q.app c.domain) e).trans l))
  refine ⟨B,c.b,c.p,fun n => ?_⟩
  apply LinearMap.ext
  intro x
  funext i
  change c.t.taylor c.b ((scalarBasis c.p B.upper c.l n i.val).read (x i)) =
    c.t.taylor c.b ((scalarBasis c.p c.d c.l n i.val).read (x i))
  rw [a]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
