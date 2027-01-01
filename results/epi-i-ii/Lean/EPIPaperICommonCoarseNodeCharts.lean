import EPIPaperICommonCoarseOrdinaryCharts

/-! I, §7.5. On the actual completed sheaves: ideal, Hom, dual and product coordinates and the evaluations on sections. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
    {f : formalRing (X.presheaf.stalk x) →+* SpecialChart K}
    {p q : formalRing (X.presheaf.stalk x)} {m j : ℕ} {ξ : K}
    (s : Uniformization (localBase π x) f p q m) (h : IsPrimitiveRoot ξ m)
    {a b : ℤ}
attribute [local instance] weightModule

section
/-! I, §7.5. The horizontal section in its regular chart gives the prescribed multiplier on every germ. -/
variable [IsLocallyNoetherian X] {I : X.IdealSheafData}

def idealChart (e : Descent.AtNode s h j I) (hj : j < m) :
    Chart s h I.sheaf (j:ℤ) :=
  ((idealHat I x).trans e.e.symm).trans
    (LinearEquiv.ofEq _ _ (by rw [eig,residue_nat hj]))

theorem idealChart_germ (e : Descent.AtNode s h j I) (hj : j < m)
    (hx : x ∈ U) (t : Γ(I.sheaf,U)) :
    equationAt K m j * (idealChart s h e hj (germHat I.sheaf x hx t)).val =
      s.φ (algebraMap _ (formalRing (X.presheaf.stalk x))
        (X.presheaf.germ U x hx (I.sheafι.app U t))) := by
  let z := idealHat I x (germHat I.sheaf x hx t)
  change equationAt K m j * (e.e.symm z).val = _
  rw [← e.formula,e.e.apply_symm_apply]
  exact congrArg s.φ (idealHat_germ I x hx t)
end

section
/-! I, §7.5. Coordinates for Hom and the product, with the evaluation on smaller opens. -/
variable [IsLocallyNoetherian X] [M.IsFinitePresentation] [N.IsFinitePresentation]

def homChart (e : Chart s h M a) (g : Chart s h N b) :
    Chart s h (homSheaf M N) (b-a) :=
  (homHat M N x).trans (homCoordinates s h e g)

theorem homChart_germ (e : Chart s h M a) (g : Chart s h N b)
    (hx : x ∈ U) (t : Γ(homSheaf M N,U)) (i : V ⟶ U) (hv : x ∈ V) (z : Γ(M,V)) :
    (homChart s h e g (germHat _ x hx t)).val * (e (germHat M x hv z)).val =
      (g (germHat N x hv (localApply M N t i z))).val := by
  refine (homCoordinates_val s h e g (homHat M N x (germHat _ x hx t))
    (germHat M x hv z)).trans ?_
  rw [homHat_germ]

def dualChart (e : Chart s h M a) : Chart s h (dualOf M) (-a) :=
  let _ := finite_unit X
  reindex s h (zero_sub a) (homChart s h e (unitChart s h))

def productChart (e : Chart s h M a) (g : Chart s h N b) :
    Chart s h (product M N) (a+b) :=
  let _ := finite_dual M
  reindex s h (show b - -a = a+b by abel) (homChart s h (dualChart s h e) g)
end

section
/-! I, §7.5. Dual and product coordinates implement the actual evaluations of sections. -/
variable [IsLocallyNoetherian X] [M.IsFinitePresentation] [N.IsFinitePresentation]

theorem dualChart_germ (e : Chart s h M a)
    (hx : x ∈ U) (t : Γ(dualOf M,U)) (i : V ⟶ U) (hv : x ∈ V) (z : Γ(M,V)) :
    (dualChart s h e (germHat _ x hx t)).val * (e (germHat M x hv z)).val =
      s.φ (algebraMap _ (formalRing (X.presheaf.stalk x))
        (X.presheaf.germ V x hv (localApply M (𝟙_ X.Modules) t i z))) := by
  have := finite_unit X
  exact (homChart_germ s h e (unitChart s h) hx t i hv z).trans (unitChart_germ s h hv _)

theorem productChart_germ (e : Chart s h M a) (g : Chart s h N b)
    (hx : x ∈ U) (t : Γ(product M N,U)) (i : V ⟶ U) (hv : x ∈ V) (z : Γ(dualOf M,V)) :
    (productChart s h e g (germHat _ x hx t)).val *
      (dualChart s h e (germHat _ x hv z)).val =
      (g (germHat N x hv (localApply (dualOf M) N t i z))).val := by
  have := finite_dual M
  exact homChart_germ s h (dualChart s h e) g hx t i hv z
end

end
end EPI.FastChain.Coarse
