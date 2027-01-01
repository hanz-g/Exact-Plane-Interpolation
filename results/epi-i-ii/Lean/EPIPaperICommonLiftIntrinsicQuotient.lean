import EPIPaperICommonLiftLocalData
import EPIPaperICommonLiftPresentation
import EPIActualNonzeroLineMono
import EPIPaperICommonLiftTransportFrame

/-! The projected frame of the conormal extension is dual to the actual equation frame -/

/-! The projected second basis vector is the unique reciprocal to the equation frame -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.LineExtension
open scoped AlgebraicGeometry
universe u
open BinaryFrame EPI.ExtRow
variable {X Y : Scheme.{u}} {U : X.Opens} {O : Y.Opens} {A B : X.Modules}
  (D : ExtRow A A) (b : B ⟶ A) (g : Y ⟶ X) (h : O ≤ g ⁻¹ᵁ U)


variable {ε : Γ(X,⊤)} (p : globalSectionsSmul D.E ε = D.p ≫ D.i)
  (hg : g.appTop ε = 0) (L : InvertibleSheaf Y)
  (r : (pullback g).obj A ≅ L.obj.dual)

variable (T : Thickening ε B) (R : EPI.ActualNormalConnecting.LineExtension.Rows L)

def reciprocal (e : LineFrame L.dual.obj O) : LineFrame L.obj O :=
  let t := (unitFrame O).via (trivialization L)
  e.untwist t ((twistFrame L.obj e).symm t.section₀) ((twistFrame L.obj e).apply_symm_apply _)

theorem reciprocal_eq (e : LineFrame L.dual.obj O) (s : Γ(L.obj,O)) :
    s = (reciprocal L e).section₀ ↔
      tmulRight L.obj (L:=L.dual.obj) (U:=O) e.section₀ s =
        ((unitFrame O).via (trivialization L)).section₀ :=
  (LinearEquiv.eq_symm_apply _)

theorem reciprocal_congr (e e' : LineFrame L.dual.obj O) (k : e.section₀ = e'.section₀) :
    (reciprocal L e).section₀ = (reciprocal L e').section₀ := by
  rw [reciprocal_eq,← k]
  exact (reciprocal_eq L e _).mp rfl

theorem reciprocal_restrict (e : LineFrame L.dual.obj O) {P : Y.Opens} (i : P ⟶ O) :
    ((reciprocal L e).restrict i).section₀ = (reciprocal L (e.restrict i)).section₀ := by
  apply (reciprocal_eq L _ _).mpr
  have y := (reciprocal_eq L e _).mp rfl
  have t := congrArg ((L.obj ⊗ L.dual.obj).presheaf.map i.op) y
  rw [map_tmulRight] at t
  refine t.trans ?_
  refine (Hom.naturality_apply (trivialization L).hom i _).symm.trans ?_
  exact congrArg ((trivialization L).hom.app P) (map_one (Y.presheaf.map i.op).hom)

variable {D b g L r T R}
variable (C : Local D b g T) (Q : Square D b g L r T R) {H : Y.Modules}

theorem Local.projected (w : LineFrame H C.region) :
    (C.chart p hg Q w).good.projects.choose.section₀ =
      (reciprocal L (generator D g C.inside p hg L r C.frame)).section₀ := by
  let n := generator D g C.inside p hg L r C.frame
  refine (C.chart p hg Q w).good.projects.choose_spec.symm.trans ?_
  rw [C.chart_top]
  apply (reciprocal_eq L n _).mpr
  exact (whiskerRight_app_tmulRight R.E (L:=L.dual.obj) (U:=C.region)
    R.p n.section₀ (Q.liftSection C.inside n C.pair)).symm.trans
      ((congrArg (((twist L).map R.p).app C.region) (Q.recover C.inside n C.pair)).trans
        (Q.right_read C.inside hg C.pair C.second_pair))

end
end EPI.Incidence.Coble.TwoWeights.Lift

namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow EPI.ExtRow.Thickening BiranII.NativeClosedLineDiagram
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPI.ActualNormalConnecting.LineExtension
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {M : X.Modules} (C : Realized K M)
  {Y : Scheme.{u}} (j : X ⟶ Y) {ε : Γ(Y,⊤)}
  (T : Thickening ε (Thickening.central j)) (N : InvertibleSheaf Y) (e : M ≅ (pullback j).obj N.obj)
  (hp : T.p = Thickening.quotient j)
open BinaryFrame
variable (d : M ≅ (pullback j).obj N.obj)

section
/-! The section determines the entire change of trivializations, hence the simultaneous scaling cancels on every open -/
theorem detect_endomorphism [IsIntegral X] (p q : M ⟶ M)
    (z : p.app ⊤ C.section₀ = q.app ⊤ C.section₀) : p = q := by
  by_contra k
  have t := line_app_injective C.frames C.frames (sub_ne_zero.mpr k) ⊤
  apply C.nz
  apply t
  rw [Hom.sub_app,map_zero]
  exact sub_eq_zero.mpr z

variable (a : Γ(Y,⊤)ˣ)
  (h : e.hom.app ⊤ C.section₀ = j.appTop a.val • d.hom.app ⊤ C.section₀)

include h in
theorem model_scale [IsIntegral X] :
    e.hom ≫ d.inv = M.globalSectionsSmul (j.appTop a.val) := by
  apply detect_endomorphism C
  refine (congrArg (d.inv.app ⊤) h).trans ?_
  rw [d.inv.app_smul,globalSectionsSmul_app_top_apply]
  exact congrArg ((j.appTop a.val : Γ(X,⊤)) • ·)
    (congrArg (fun f : M ⟶ M => f.app ⊤ C.section₀) d.hom_inv_id)

include h in
theorem inverse_scale [IsIntegral X] (U : Y.Opens) (s : Γ((pullback j).obj N.obj,j ⁻¹ᵁ U)) :
    e.inv.app (j ⁻¹ᵁ U) (j.app U (resUnit a U).val • s) = d.inv.app (j ⁻¹ᵁ U) s := by
  have v : e.inv ≫ M.globalSectionsSmul (j.appTop a.val) = d.inv := by
    rw [← model_scale C j N e d a h,Iso.inv_hom_id_assoc]
  rw [e.inv.app_smul,resUnit_fiber]
  refine Eq.trans ?_ (congrArg (fun f : (pullback j).obj N.obj ⟶ M =>
    f.app (j ⁻¹ᵁ U) s) v)
  change _ = (M.globalSectionsSmul _).app _ (e.inv.app _ _)
  rw [globalSectionsSmul_app]
  rfl

include h in
theorem frame_scale_cancel [IsIntegral X] {U : Y.Opens} (n : LineFrame N.obj U) :
    e.inv.app (j ⁻¹ᵁ U) (j.pullbackSections N.obj U (scaledFrame a n).section₀) =
      d.inv.app (j ⁻¹ᵁ U) (j.pullbackSections N.obj U n.section₀) := by
  refine Eq.trans ?_ (inverse_scale C j N e d a h U _)
  apply congrArg (e.inv.app (j ⁻¹ᵁ U))
  let g := j.pullbackSectionsLE N.obj U (j ⁻¹ᵁ U) le_rfl
  refine (j.pullbackSectionsLE_self _ _ _).symm.trans ?_
  refine (g.map_smulₛₗ (resUnit a U).val n.section₀).trans ?_
  have k : (j.appLE U _ le_rfl).hom (resUnit a U).val =
      j.app U (resUnit a U).val := ConcreteCategory.congr_hom j.appLE_eq_app _
  rw [k]
  exact congrArg ((j.app U (resUnit a U).val : Γ(X,j ⁻¹ᵁ U)) • ·)
    (j.pullbackSectionsLE_self N.obj U n.section₀)
end

section
/-! Read the reduced equation coefficient on the central divisor. The ambient normalization cancels against the inverse model map -/
variable {U : Y.Opens} {O : C.ideal.subscheme.Opens}


theorem reduce_then_restrict (s : Γ(N.obj,U)) :
    (restrictLine j N).app (j ⁻¹ᵁ U)
      (j.pullbackSections (reducedLine j N) U ((reduceLine j N).app U s)) =
        j.pullbackSections N.obj U s := by
  refine (congrArg ((restrictLine j N).app _) (j.pullbackSections_naturality N.obj U
    (reduceLine j N) s).symm).trans ?_
  exact congrArg (fun f : (pullback j).obj N.obj ⟶ (pullback j).obj N.obj =>
    f.app (j ⁻¹ᵁ U) (j.pullbackSections N.obj U s)) (restrict_reduce j N)

theorem direction_on_reduction (h : O ≤ (C.through j) ⁻¹ᵁ U) (s : Γ(N.obj,U)) :
    (C.fromDirection j T N e hp).hom.app O
      ((C.through j).pullbackSectionsLE (reducedLine j N) U O h
        ((T.overLine N).p.app U s)) =
      C.iso.hom.app O (C.ideal.subschemeι.pullbackSectionsLE M (j ⁻¹ᵁ U) O h
        (e.inv.app (j ⁻¹ᵁ U) (j.pullbackSections N.obj U s))) := by
  let g := C.ideal.subschemeι
  let A := reducedLine j N
  let t := (reduceLine j N).app U s
  let f := restrictLine j N ≫ e.inv
  let q := g.pullbackSectionsLE M (j ⁻¹ᵁ U) O h
  let k := g.pullbackSectionsLE ((pullback j).obj A) (j ⁻¹ᵁ U) O h
  have p := j.pullbackSectionsLE_comp A U g (j ⁻¹ᵁ U) le_rfl h t
  have p₀ := congrArg k (j.pullbackSectionsLE_self A U t)
  have p₁ := g.pullbackSectionsLE_naturality ((pullback j).obj A)
    (j ⁻¹ᵁ U) O h f (j.pullbackSections A U t)
  have p₂ := congrArg q (congrArg (e.inv.app (j ⁻¹ᵁ U)) (reduce_then_restrict j N s))
  rw [over_reduce j N T hp,fromDirection_hom]
  exact congrArg (C.iso.hom.app O) ((congrArg (((pullback g).map f).app O)
    (p.trans p₀)).trans (p₁.trans p₂))

def normalFrame (C : Realized K M) {O : C.ideal.subscheme.Opens}
    (l : LineFrame ((pullback C.ideal.subschemeι).obj M) O) :
    LineFrame (conormalBundle C.cartier).dual.obj O :=
  l.via (C.iso ≪≫ (eqToIso (InvertibleSheaf.dual_obj (conormalBundle C.cartier))).symm)

theorem generator_on_central [IsIntegral X] (a : Γ(Y,⊤)ˣ)
    (w : e.hom.app ⊤ C.section₀ = j.appTop a.val • d.hom.app ⊤ C.section₀)
    (h : O ≤ (C.through j) ⁻¹ᵁ U) (n : LineFrame N.obj U) :
    (generator (T.overLine N) (C.through j) h (T.parameter_line N) (zero_on_divisor C j T)
        (conormalBundle C.cartier) (C.fromDirection j T N e hp) (scaledFrame a n)).section₀ =
      (normalFrame C (transport j d C.ideal.subschemeι h n)).section₀ := by
  refine (generator_read (T.overLine N) (C.through j) h (T.parameter_line N) (zero_on_divisor C j T)
    (conormalBundle C.cartier) (C.fromDirection j T N e hp) (scaledFrame a n)).trans ?_
  have v := direction_on_reduction C j T N e hp h (scaledFrame a n).section₀
  have l := frame_scale_cancel C j N e d a w n
  let c := (eqToIso (InvertibleSheaf.dual_obj (conormalBundle C.cartier))).inv
  exact congrArg (c.app O) (v.trans (congrArg (C.iso.hom.app O) (congrArg
    (C.ideal.subschemeι.pullbackSectionsLE M (j ⁻¹ᵁ U) O h) l)))
end

section
/-! The conormal frame is intrinsic on the divisor. Neither the thickening nor its lifted equation occurs in the result -/
def conormalFrame (C : Realized K M) {O : C.ideal.subscheme.Opens}
    (l : LineFrame ((pullback C.ideal.subschemeι).obj M) O) :
    LineFrame (conormalBundle C.cartier).obj O :=
  reciprocal _ (normalFrame C l)

theorem conormalFrame_compare {O P W : C.ideal.subscheme.Opens}
    (s : LineFrame ((pullback C.ideal.subschemeι).obj M) O)
    (t : LineFrame ((pullback C.ideal.subschemeι).obj M) P)
    (i : W ⟶ O) (k : W ⟶ P)
    (p : (s.restrict i).section₀ = (t.restrict k).section₀) :
    ((conormalFrame C s).restrict i).section₀ = ((conormalFrame C t).restrict k).section₀ := by
  unfold conormalFrame
  rw [reciprocal_restrict,reciprocal_restrict]
  apply reciprocal_congr
  let e := C.iso ≪≫ (eqToIso (InvertibleSheaf.dual_obj (conormalBundle C.cartier))).symm
  exact (Hom.naturality_apply e.hom i s.section₀).symm.trans
    ((congrArg (e.hom.app W) p).trans (Hom.naturality_apply e.hom k t.section₀))

variable {C j T N e hp d}
  (S : Presentation C j T N e hp d)
  (B : Neighborhood C j N d)
  {H : C.ideal.subscheme.Modules}

theorem Presentation.chart_quotient [IsIntegral X] (w : LineFrame H B.region) :
    (S.chart B w).good.projects.choose.section₀ =
      (conormalFrame C (transport j d C.ideal.subschemeι B.inside B.frame)).section₀ := by
  let A := (B.scale S.matches_eq).data T hp
  refine (Local.projected (T.parameter_line N) (zero_on_divisor C j T) A S.square w).trans ?_
  exact reciprocal_congr (conormalBundle C.cartier) _ _
    (generator_on_central C j T N e hp d S.unit S.matches_eq B.inside B.frame)
end

end
end EPI.Incidence.Coble.TwoWeights.Lift
