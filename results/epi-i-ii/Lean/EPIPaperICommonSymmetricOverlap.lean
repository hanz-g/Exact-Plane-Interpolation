import EPIPaperICommonSymmetricAdapted

/-! Any two adapted bases with the same subline generator are related on overlap by a unit and a translation. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

variable {j : D ⟶ V} {q : V ⟶ W}
variable {b : Pair V U} {b' : Pair V O}

theorem LineFrame.ratio (e e' : LineFrame T U) :
    ∃ u : Γ(X,U)ˣ, e.section₀ = (u : Γ(X,U)) • e'.section₀ := by
  obtain ⟨x,h⟩ := e'.at_self.2 e.section₀
  obtain ⟨y,t⟩ := e.at_self.2 e'.section₀
  change x • e'.section₀ = e.section₀ at h
  change y • e.section₀ = e'.section₀ at t
  have l : x*y = 1 := e.at_self.1 (by
    change (x*y) • e.section₀ = (1 : Γ(X,U)) • e.section₀
    rw [mul_smul,t,h,one_smul])
  exact ⟨⟨x,y,l,(mul_comm _ _).trans l⟩,h.symm⟩

theorem Adapted.first (f : O ⟶ U) {e : LineFrame D U}
    (t : Adapted j q e b) (r : Adapted j q (e.restrict f) b') :
    shrink V f (b false) = b' false := by
  rw [← t.includes,← r.includes]
  exact (Hom.naturality_apply j f e.section₀).symm

theorem Adapted.second (f : O ⟶ U) {e : LineFrame D U} {e' : LineFrame D O}
    (t : Adapted j q e b) (r : Adapted j q e' b') :
    ∃ (u : Γ(X,O)ˣ) (z : Γ(X,O)),
      shrink V f (b true) = (u : Γ(X,O)) • b' true + z • b' false := by
  obtain ⟨p,hp⟩ := t.projects
  obtain ⟨l,hl⟩ := r.projects
  obtain ⟨u,k⟩ := (p.restrict f).ratio l
  let Q := ((sectionsFunctor O).map q).hom
  have g : Q (shrink V f (b true)) = (p.restrict f).section₀ := by
    change q.app O (V.presheaf.map f.op (b true)) = W.presheaf.map f.op p.section₀
    exact (Hom.naturality_apply q f (b true)).trans (congrArg (W.presheaf.map f.op) hp)
  have w : Q (b' true) = l.section₀ := hl
  have a : shrink V f (b true) - (u : Γ(X,O)) • b' true ∈ LinearMap.ker Q := by
    rw [LinearMap.mem_ker,map_sub,Q.map_smul,g,w,k]
    exact sub_self _
  obtain ⟨z,p⟩ := Submodule.mem_span_singleton.mp (r.kernel ▸ a :
    _ ∈ Submodule.span Γ(X,O) {b' false})
  exact ⟨u,z,(sub_eq_iff_eq_add'.mp p.symm)⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
