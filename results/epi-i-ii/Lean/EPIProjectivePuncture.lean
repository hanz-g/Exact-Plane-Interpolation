import EPIProjectivePunctureCoordinates

/-! Extension of sections of the actual projective twist from the
complement of finitely many marked points, over an arbitrary ring. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameModule
open scoped AlgebraicGeometry
open Bridge
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R]
variable {ι : Type*} {T : Finset ι} {p q : ι → R} {V : (PlaneProj R).Opens}

def away (i : Fin 2) (v : ι → R) (L : Finset ι) : (PlaneProj R).Opens :=
  (PlaneProj R).basicOpen (planeRing R (strip i v L))

theorem chart_extension (a : away 0 p T ≤ V) (b : away 1 q T ≤ V)
    (k : V ≤ XZeroOpen R) (d : ℕ) (s : Γ(Twist R (d : ℤ),V)) :
    ∃! r : Γ(Twist R (d : ℤ),XZeroOpen R),
      (Twist R (d : ℤ)).presheaf.map (homOfLE k).op r = s := by
  let E := originalSubopenFrameLinearEquiv R d (le_refl (XZeroOpen R))
  let D := originalSubopenFrameLinearEquiv R d k
  obtain ⟨r,e,u⟩ := extend (plane_affine R)
    (equiv_regular (planeRing R) (strip_regular 0 p T))
    (equiv_regular (planeRing R) (strip_regular 1 q T))
    ((grid p q T T).map (planeRing R)) a b k (D.symm s)
  have square (t : Γ(Twist R (d : ℤ),XZeroOpen R)) :
      D.symm ((Twist R (d : ℤ)).presheaf.map (homOfLE k).op t) =
        restr k (E.symm t) :=
    xZeroCoordinateOn_restrict R d (homOfLE k) k le_rfl t
  refine ⟨E r, D.symm.injective ?_, ?_⟩
  · rw [square,E.symm_apply_apply,e]
  · intro t ht
    apply E.symm.injective
    rw [E.symm_apply_apply]
    exact u _ ((square t).symm.trans (congrArg D.symm ht))

theorem fill {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens}
    (i : U ≤ W) (j : V ≤ W) (cov : U ⊔ V = W)
    (h : ∀ s : Γ(M,U ⊓ V), ∃! r : Γ(M,U),
      M.presheaf.map (homOfLE inf_le_left).op r = s)
    (s : Γ(M,V)) : ∃! t : Γ(M,W), M.presheaf.map (homOfLE j).op t = s := by
  subst W
  obtain ⟨a,e,z⟩ := h (M.presheaf.map (homOfLE inf_le_right).op s)
  obtain ⟨t,⟨u,v⟩,w⟩ := M.isSheaf.existsUnique_gluing_sup a s e
  refine ⟨t,v,fun r hr => w r ⟨z _ ?_,hr⟩⟩
  rw [← hr]
  change (M.presheaf.map (homOfLE le_sup_left).op ≫
    M.presheaf.map (homOfLE inf_le_left).op) r =
    (M.presheaf.map (homOfLE j).op ≫ M.presheaf.map (homOfLE inf_le_right).op) r
  rw [← Functor.map_comp,← Functor.map_comp]
  rfl

theorem projective_extension (a : away 0 p T ≤ V) (b : away 1 q T ≤ V)
    (cover : XZeroOpen R ⊔ V = ⊤) (d : ℕ) (s : Γ(Twist R (d : ℤ),V)) :
    ∃! t : Γ(Twist R (d : ℤ),⊤),
      (Twist R (d : ℤ)).presheaf.map (homOfLE le_top).op t = s :=
  fill _ le_top le_top cover
    (chart_extension (le_inf ((PlaneProj R).basicOpen_le _) a)
      (le_inf ((PlaneProj R).basicOpen_le _) b) inf_le_left d) s

end
end EPI.Incidence.Coble.Hartogs
