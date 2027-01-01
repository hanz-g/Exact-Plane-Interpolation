import EPIPaperICommonFibreConductorBasis
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame

/-! I, §7.5. The scalar equalizer criterion on affine opens implies exactness and unique descent for every fixed-rank bundle. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V T : X.Modules}
    {m : ℕ} (g : Y ⟶ X)


section
/-! Affine opens with finite frames of a fixed vector bundle form a topological basis. -/
open TopologicalSpace
open TauCeti.AlgebraicGeometry
variable {r : ℕ}

namespace NodePair

abbrev FrameOpen (E : FiniteLocallyFreeSheaf.FixedRank X r) :=
  {U : X.Opens // IsAffineOpen U ∧ Nonempty (Module.Basis (Fin r) Γ(X,U) Γ(E.obj.obj,U))}

theorem frame_open_basis (E : FiniteLocallyFreeSheaf.FixedRank X r) :
    Opens.IsBasis (Set.range (fun u : FrameOpen E => u.val)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro W x hx
  obtain ⟨U,h,hxU,i,b⟩ := E.exists_isAffineOpen_basis_sections hx
  exact ⟨U,⟨⟨U,h,b⟩,rfl⟩,hxU,i⟩

end NodePair
end

section
/-! Exactness for the two scalar differences on all affine opens is enough for every fixed-rank vector bundle. -/
open TopologicalSpace
open TauCeti.AlgebraicGeometry
variable {r : ℕ}

namespace NodePair
variable {Z : Scheme.{u}} {g} (s t : NodePair g Z)

def AffineEqualizer (s t : NodePair g Z) : Prop :=
  ∀ U : X.Opens, IsAffineOpen U → s.ScalarEqualizer t U

theorem exact_of_scalar [IsAffineHom g] [IsAffineHom s.x] [IsAffineHom t.x]
    (q : s.AffineEqualizer t) (E : FiniteLocallyFreeSheaf.FixedRank X r) :
    Mono (inclusion g E.obj.obj) ∧ (s.conductor t E.obj.obj).Exact := by
  apply s.exact_of_basis t (frame_open_basis E)
  rintro ⟨U,h,⟨b⟩⟩
  exact ScalarEqualizer.localLift s t (q U h) h (h.preimage g) (h.preimage s.x) (h.preimage t.x) b

theorem descend_of_scalar [IsAffineHom g] [IsAffineHom s.x] [IsAffineHom t.x]
    (q : s.AffineEqualizer t) (E : FiniteLocallyFreeSheaf.FixedRank X r)
    (j : lifted g T ⟶ lifted g E.obj.obj) :
    (∃! a : T ⟶ E.obj.obj, (pullback g).map a = j) ↔ s.Matches j ∧ t.Matches j := by
  obtain ⟨m,e⟩ := s.exact_of_scalar t q E
  exact s.unique_descent t e j

end NodePair
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
