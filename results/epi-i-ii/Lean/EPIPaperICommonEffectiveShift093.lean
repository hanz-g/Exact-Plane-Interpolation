import EPIPaperIScalarQuadraticMonomial
import EPIPaperIScalarFiniteAtlas

/-! I, §10.1. Copy global sections with a power of the trace absorbed into the coefficient line. The simultaneous Taylor frames are unchanged. -/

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

open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
open EPI.Elliptic.TateLine
variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F]
    [IsTopologicalRing F] {q p a : Fˣ} {N : ℕ} {s : ℕ → ℤ}
    {x : ℤ}

section
/-! Copy a scalar section by moving positive trace factors into the total degree. -/
variable {H : InvertibleSheaf X} {t i : ℕ}
variable (j : ((powerLine P t).tensorProduct L).obj ≅ H.obj)

/-- Put t copies of the trace line in the coefficient bundle.
On the remaining rows the frames at total degree m+t are literally the
same, before Taylor expansion. -/
abbrev TripleFrame.shift (B : TripleFrame P M L) : TripleFrame P M H :=
  ⟨B.domain,B.p,B.d,((B.p.powLine t).mulLine B.l).via j⟩

theorem shifted_section (hi : i ≤ m) (y : Γ((scalarLine P M H m i).obj,⊤)) :
    ∃ z : Γ((scalarLine P M L (m+t) i).obj,⊤), ∀ A : TripleFrame P M L,
      (A.res (m+t) i).read z = ((A.shift j).res m i).read y := by
  let v (A : TripleFrame P M L) :=
    ((A.shift j).res m i).read y • (A.res (m+t) i).section₀
  have a := basis_glue _ (triple_cover P M L) (scalarLine P M L (m+t) i).obj v
    (fun A B f => by
      obtain ⟨p,h⟩ := transitions B.p A.p f
      obtain ⟨q,k⟩ := transitions B.d A.d f
      obtain ⟨r,l⟩ := transitions B.l A.l f
      refine copy_piece (b:=(B.shift j).res m i) (b':=(A.shift j).res m i)
        (e:=B.res (m+t) i) (e':=A.res (m+t) i)
        (scalar_basis_change h k (((h.power t).prodLine l).via j) m i) ?_ y
      have z := scalar_basis_change h k l (m+t) i
      rw [show m+t-i = m-i+t by omega,pow_add] at z
      rw [show p^(m-i)*q^i*(p^t*r) = p^(m-i)*p^t*q^i*r by ring]
      exact z)
  obtain ⟨z,h,_⟩ := a
  exact ⟨z,fun B => ((B.res (m+t) i).read_eq z _).mpr (h B)⟩
end

section
/-! Restrict the theta comparison to the rows of the original line system. -/
variable {H : InvertibleSheaf X} {t i : ℕ}
variable (j : ((powerLine P t).tensorProduct L).obj ≅ H.obj)

def LineAtlas.shift : LineAtlas K I P M H :=
  ⟨c.t,c.domain,c.affine,c.b,c.p,c.d,((c.p.powLine t).mulLine c.l).via j⟩

theorem LineAtlas.shift_simple (h : c.Simple) : (c.shift j).Simple :=
  ⟨h.supported,h.simple,h.parameter⟩

theorem LineAtlas.shift_read (i : Fin (m+1))
    (x : Γ((scalarLine P M H m i.val).obj,⊤)) :
    ∃ y : Γ((scalarLine P M L (m+t) i.val).obj,⊤),
      c.read (m:=m+t) ⟨i.val,by omega⟩ y = (c.shift j).read i x := by
  obtain ⟨y,h⟩ := shifted_section (P:=P) (M:=M) j (show i.val ≤ m by omega) x
  exact ⟨y,congrArg (c.t.taylor c.b) (h ⟨c.domain,c.p,c.d,c.l⟩)⟩

theorem LineAtlas.shift_match {S : Type*} [Field S] [Algebra F S]
    (h : c.MatchThrough r S q p a (m+t) N) : (c.shift j).MatchThrough r S q p a m N := by
  obtain ⟨φ,o,b,g,v,l,k,h⟩ := h
  refine ⟨φ,o,b,g,v,l,k,fun i x => ?_⟩
  obtain ⟨y,hx⟩ := c.shift_read j i x
  rw [← hx]
  exact h ⟨i.val,by omega⟩ y
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
