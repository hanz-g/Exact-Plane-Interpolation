import EPIPaperICommonNormalParameterPullback093

/-! Paper I, Section 2. The first arrow in the velocity row really is the linear term of the base parameter. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.LineExtension
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ExtRow
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open scoped AlgebraicGeometry
universe u
variable {X Z : Scheme.{u}}

section
/-! The first arrow is the parameter class in the conormal, with no unknown scalar. -/
variable {A U : X.Modules} {ε : Γ(X,⊤)} (g : Z ⟶ X) [IsClosedImmersion g]
  (D : ExtRow A A) (b : U ⟶ A) (L : InvertibleSheaf Z)
  (r : (Scheme.Modules.pullback g).obj A ≅ L.obj.dual)
  (e : (D.along b).E ≅ siteTensor D.E g.ker.sheaf)
  (hD : globalSectionsSmul D.E ε = D.p ≫ D.i) (hg : g.appTop ε = 0)
  (hE : HasNativeCofinalFrames D.E)
  (he : e.hom ≫ nativeIdealLineMultiplication g.ker D.E = Limits.pullback.fst D.p b)

/-- The class of an actual regular function vanishing on the immersion. -/
def linearTerm (t : Γ(X,⊤)) (z : g.appTop t = 0) :
    unitLine Z ⟶ conormalAlong g.ker g :=
  pulledUnit g (g.ker.sheaf.unitHomEquivTop.symm
    (g.ker.sectionMk t (g.mem_ker_sections_iff.mpr z)))

include hE he in
theorem parameter_identified (T : Thickening ε U)
    (i : unitLine Z ⟶ conormalAlong g.ker g) (p : conormalAlong g.ker g ⟶ L.obj)
    (v : Compared T g D b L r (ambient_conormal g.ker D b g L r e hD hg) i p) :
    i = linearTerm g ε hg := by
  have m := read_parameter g D b L r e hD hg hE he
    (g.ker.sectionMk ε (g.mem_ker_sections_iff.mpr hg)) rfl
  apply (twist L).map_injective
  apply (cancel_epi (r ≪≫ (unitor L).symm).hom).mp
  exact v.1.symm.trans m
end

section
/-! The geometric obstruction row with the actual linear term of the time parameter. -/
open EPI.ExtRow.Thickening EPI.ActualNormalConnecting.Realized
variable {k : Type u} [Field k] [Z.Over (Spec (.of k))]
  {L : Z.Modules} (C : Realized k L)
  {Y : Scheme.{u}} (j : Z ⟶ Y) {ε : Γ(Y,⊤)} (T : Thickening ε (central j))
  (N : InvertibleSheaf Y) (e : L ≅ (Scheme.Modules.pullback j).obj N.obj)

theorem parameter_row [IsClosedImmersion j] [IsIntegral Z] (hp : T.p = quotient j) :
    ∃ (a : unitLine C.ideal.subscheme ⟶ C.inFamily j)
      (b : C.inFamily j ⟶ conormal C.ideal) (z : a ≫ b = 0)
      (s : (ShortComplex.mk a b z).ShortExact),
      C.velocityClass j T N e = C.cls ⟨_,a,b,z,s⟩ ∧
      ∃ hz : (C.through j).appTop ε = 0, a = linearTerm (C.through j) ε hz := by
  obtain ⟨w,hw⟩ := C.model_equation e
  obtain ⟨q,hq,z,s⟩ := central_equation j C.ideal.subschemeι T hp N (C.equationArrow ≫ e.hom) w hw
  have hε : (C.through j).appTop ε = 0 := by
    rw [Realized.through,Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply,central_zero j T,map_zero]
  obtain ⟨m,a,b,h,r,hm,cm,hc⟩ := first_order_conormal T (C.through j) (T.overLine N)
    (C.sourceArrow j N e) (conormalBundle C.cartier) (C.fromDirection j T N e hp)
    (T.parameter_line N) hε (frames_line N) q hq z s
  exact ⟨a,b,h,r,(C.velocity_read j T N e hp).trans hc,hε,
    parameter_identified _ _ _ _ _ m (T.parameter_line N) hε (frames_line N) hm T a b cm⟩
end

end
end EPI.Incidence.Coble.NormalPencil
