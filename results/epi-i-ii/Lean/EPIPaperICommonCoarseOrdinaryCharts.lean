import EPIPaperICommonCoarseCoherentHom
import EPIPaperICommonDescentIndependentCharacters
import EPIPaperICommonDescentHomOfCharacters
import TauCeti.AlgebraicGeometry.LineBundle.Stalk

/-! I, §7.5. The actual completed coordinates and germs of ordinary lines. -/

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
/-! I, §7.5. The completed chart of an ordinary line and the actual germs in its frame. -/
/-- Completed coordinates for the *sections* of a coherent sheaf on
the coarse family. The chart remembers the actual completed module. -/
abbrev Chart (M : X.Modules) (a : ℤ) := Coordinates s h (hat M x) a

def unitChart : Chart s h (𝟙_ X.Modules) 0 :=
  (ringHat x).trans (zeroCoordinates s h)

theorem unitChart_germ (hx : x ∈ U) (t : Γ(X,U)) :
    (unitChart s h (germHat (𝟙_ X.Modules) x hx t)).val =
      s.φ (algebraMap _ (formalRing (X.presheaf.stalk x)) (X.presheaf.germ U x hx t)) := by
  rw [unitChart,LinearEquiv.trans_apply,zeroCoordinates_val,ringHat_germ]

def ofFrame (e : M.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x) :
    Chart s h M 0 :=
  (AdicCompletion.congr _ e).trans (zeroCoordinates s h)

theorem ofFrame_germ (e : M.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x)
    (hx : x ∈ U) (t : Γ(M,U)) :
    (ofFrame s h e (germHat M x hx t)).val =
      s.φ (algebraMap _ (formalRing (X.presheaf.stalk x)) (e (M.presheaf.germ U x hx t))) := by
  exact congrArg s.φ (AdicCompletion.map_of (maximalIdeal (X.presheaf.stalk x)) e.toLinearMap
    (M.presheaf.germ U x hx t))

def lineChart (L : InvertibleSheaf X) : Chart s h L.obj 0 :=
  ofFrame s h (nonempty_linearEquiv_stalk_of_isInvertible L.obj x).some.symm
end

end
end EPI.FastChain.Coarse
