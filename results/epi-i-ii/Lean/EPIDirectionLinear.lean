import EPISliceOnCentre

/-! Linearity on the central fibre. Directions can be realized by different
schemes and may use different models of the pulled-back line bundle. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting Thickening
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
variable {X Z : Scheme.{u}} {i : Z ⟶ X}


structure Direction (i : Z ⟶ X) where
  Y : Scheme.{u}
  f : Y ⟶ X
  j : Z ⟶ Y
  h : j ≫ f = i
  ε : Γ(Y,⊤)
  T : Thickening ε (central j)
  hp : T.p = quotient j

namespace Direction
variable (D : Direction i)

abbrev induced (M : InvertibleSheaf X) (N : InvertibleSheaf D.Y)
    (e : (pullback D.f).obj M.obj ≅ N.obj) :=
  onFibre D.f D.j D.h M N e

abbrev obstruction (M : InvertibleSheaf X) (N : InvertibleSheaf D.Y)
    (e : (pullback D.f).obj M.obj ≅ N.obj)
    (a : unitLine Z ⟶ (pullback i).obj M.obj) :=
  directionClass D.j D.T N (D.induced M N e) a

variable {k : Type u} [Field k] [Z.Over (Spec (CommRingCat.of k))]
  {V : Type v} [AddCommGroup V] [Module k V] {ι : Type w}

def Evaluates (s : ι → Γ(X,⊤)) (t : ι → V →ₗ[k] k) (v : V) : Prop :=
  ∃ c : ι → Γ(D.Y,⊤), (∀ l, D.f.appTop (s l) = c l * D.ε) ∧
    ∀ l, D.j.appTop (c l) = baseRingToGlobalSections k Z (t l v)

theorem linear [IsClosedImmersion i]
    {s : ι → Γ(X,⊤)} (t : ι → V →ₗ[k] k)
    (gen : i.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range s)))
    (d : V → Direction i) (eval : ∀ v, (d v).Evaluates s t v)
    (M : InvertibleSheaf X) (N : ∀ v, InvertibleSheaf (d v).Y)
    (e : ∀ v, (pullback (d v).f).obj M.obj ≅ (N v).obj)
    (a : unitLine Z ⟶ (pullback i).obj M.obj) :
    ∃ l : V →ₗ[k] Cohomology ((pullback i).obj M.obj) 1,
      ∀ v, l v = (d v).obstruction M (N v) (e v) a := by
  obtain ⟨b,gb,hb⟩ := line_generators i M s gen
  refine linear_slices i (lineRow i M) (under i M a) (𝟙 _) s t b hb
    (fun _ _ => Generates.restrict i gb _ _) _ (fun v => ?_)
  obtain ⟨c,hs,hc⟩ := eval v
  exact into_slice M a gen (d v).f (d v).j (d v).h (d v).T (d v).hp (N v) (e v) c hs hc

end Direction
end
end EPI.ExtRow
