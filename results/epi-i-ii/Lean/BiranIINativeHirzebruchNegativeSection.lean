import BiranIINativeProjectiveRankOneIso
import TauCeti.AlgebraicGeometry.RelativeProj.ClosedImmersion
import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-! The actual quotient O⊕O(h)→O gives the distinguished negative section of the literal
Hirzebruch ruling (quotient convention). Use the native degree-one symmetric algebra epimorphism
and its actual relative-Proj closed immersion. The tautological O(1) has trivial class on this
section, since on P(O) its actual universal quotient is an isomorphism. The construction does
not claim the conormal ideal identification or the self-intersection. -/
namespace BiranII.NativeHirzebruchNegativeSection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles
open TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeProjectiveRankOneIso
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeProjectiveQuotientMap {P : Scheme.{u}}
    (F G : QuasicoherentSheaf P) (q : F.obj ⟶ G.obj) [Epi q] :
    projectiveBundle P G.obj ⟶ projectiveBundle P F.obj := by
  let φ := ((gradedSymmetricAlgebra P).map (ObjectProperty.homMk q)).hom
  let _ : Epi (φ.hom.hom 1) := QuasicoherentSheaf.epi_gradedSymmetricAlgebra_map_one F q
  exact CommMon.relativeProjMap φ (CommMon.irrelevant_le_map_of_epi_one φ
    (isGeneratedInDegreeOne_gradedSymmetricAlgebra G))

theorem actual_native_projective_quotient_map
    {P : Scheme.{u}} (F G : QuasicoherentSheaf P) (q : F.obj ⟶ G.obj) [Epi q] :
    let j := nativeProjectiveQuotientMap F G q
    j ≫ projectiveBundle.projection P F.obj = projectiveBundle.projection P G.obj ∧
    IsClosedImmersion j ∧
    LineBundleClass.pullback j (mk (projectiveBundle.twistingSheaf P F.obj 1)) =
      mk (projectiveBundle.twistingSheaf P G.obj 1) := by
  intro j
  let A := ((gradedSymmetricAlgebra P).obj G).obj
  let B := ((gradedSymmetricAlgebra P).obj F).obj
  let φ : B ⟶ A := ((gradedSymmetricAlgebra P).map (ObjectProperty.homMk q)).hom
  let _ : Epi (φ.hom.hom 1) := QuasicoherentSheaf.epi_gradedSymmetricAlgebra_map_one F q
  let hφ := CommMon.irrelevant_le_map_of_epi_one φ
    (isGeneratedInDegreeOne_gradedSymmetricAlgebra G)
  have hj : j = CommMon.relativeProjMap φ hφ := rfl
  have hOver : j ≫ projectiveBundle.projection P F.obj =
      projectiveBundle.projection P G.obj := by
    rw [hj]
    exact CommMon.relativeProjMap_relativeProjToBase φ hφ
  have hClosed : IsClosedImmersion j := hj.symm ▸
    CommMon.isClosedImmersion_relativeProjMap_of_epi_one φ
      (isGeneratedInDegreeOne_gradedSymmetricAlgebra G)
  let e := CommMon.relativeProjTwistingSheafMap φ hφ 1
  have heIso : IsIso e := CommMon.isIso_relativeProjTwistingSheafMap_of_epi_one φ hφ 1
    (isGeneratedInDegreeOne_gradedSymmetricAlgebra G)
  let eIso := @asIso _ _ _ _ e heIso
  refine ⟨hOver,hClosed,?_⟩
  let MF : P.Modules := F.obj
  let MG : P.Modules := G.obj
  let _ : MF.IsQuasicoherent := F.property
  let _ : MG.IsQuasicoherent := G.property
  let LF : InvertibleSheaf (projectiveBundle P MF) := projectiveBundle.twistingSheaf P MF 1
  let LG : InvertibleSheaf (projectiveBundle P MG) := projectiveBundle.twistingSheaf P MG 1
  let t : projectiveBundle P MG ⟶ projectiveBundle P MF := CommMon.relativeProjMap φ hφ
  have hS : mk ((InvertibleSheaf.pullback t).obj LF) = mk LG :=
    mk_eq_mk_iff.mpr ⟨eIso⟩
  change LineBundleClass.pullback j (mk LF) = mk LG
  exact (congrArg (fun f : projectiveBundle P MG ⟶ projectiveBundle P MF =>
    LineBundleClass.pullback f (mk LF)) hj).trans ((pullback_mk t LF).trans hS)

abbrev nativeHirzebruchQuotientTarget (k : Type u) [Field k] :
    QuasicoherentSheaf (projectiveLine k) :=
  nativeFixedRankQuasicoherent ((InvertibleSheaf.toFixedRankOne (projectiveLine k)).obj
    (InvertibleSheaf.trivial (projectiveLine k)))

def nativeHirzebruchNegativeQuotient (k : Type u) [Field k] (h : ℕ) :
    (nativeHirzebruchBundle k h).obj ⟶ (nativeHirzebruchQuotientTarget k).obj :=
  let P := projectiveLine k
  let A := (InvertibleSheaf.toFixedRankOne P).obj (InvertibleSheaf.trivial P)
  let B := (InvertibleSheaf.toFixedRankOne P).obj (nativeHirzebruchTwist k h)
  let A₀ : P.Modules := A.obj.obj
  let B₀ : P.Modules := B.obj.obj
  (A.biprodObjIso B).hom ≫ (Limits.biprod.fst : A₀ ⊞ B₀ ⟶ A₀)

instance (k : Type u) [Field k] (h : ℕ) : Epi (nativeHirzebruchNegativeQuotient k h) := by
  let P := projectiveLine k
  let A := (InvertibleSheaf.toFixedRankOne P).obj (InvertibleSheaf.trivial P)
  let B := (InvertibleSheaf.toFixedRankOne P).obj (nativeHirzebruchTwist k h)
  let A₀ : P.Modules := A.obj.obj
  let B₀ : P.Modules := B.obj.obj
  change Epi ((A.biprodObjIso B).hom ≫ (Limits.biprod.fst : A₀ ⊞ B₀ ⟶ A₀))
  infer_instance

/-- On the actual projective bundle of an invertible sheaf, degree one
is the pullback of that same sheaf, via its actual universal quotient. -/
theorem actual_native_projective_invertible_twisting_class
    {P : Scheme.{u}} (L : InvertibleSheaf P) :
    let G := nativeFixedRankQuasicoherent ((InvertibleSheaf.toFixedRankOne P).obj L)
    mk (projectiveBundle.twistingSheaf P G.obj 1) =
      LineBundleClass.pullback (projectiveBundle.projection P G.obj) (mk L) := by
  intro G
  let M : P.Modules := G.obj
  let _ : M.IsQuasicoherent := G.property
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible P M := L.property
  let Q : Scheme.{u} := projectiveBundle P M
  let π : Q ⟶ P := projectiveBundle.projection P M
  let N : Q.Modules := (projectiveBundle.twistingSheaf P M 1).obj
  let M' : Q.Modules := (Scheme.Modules.pullback π).obj M
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Q M' :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback π M
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Q N :=
    (projectiveBundle.twistingSheaf P M 1).property
  let q : M' ⟶ N := projectiveBundle.universalQuotient P M
  let _ : Epi q := projectiveBundle.epi_universalQuotient P M
  have hqIso : IsIso q := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible q
  let qIso := @asIso _ _ _ _ q hqIso
  have h : mk ((InvertibleSheaf.pullback π).obj L) =
      mk (projectiveBundle.twistingSheaf P M 1) := mk_eq_mk_iff.mpr ⟨qIso⟩
  exact ((pullback_mk π L).trans h).symm

def nativeHirzebruchNegativeSection (k : Type u) [Field k] (h : ℕ) :
    projectiveLine k ⟶ nativeHirzebruchSurface k h := by
  let P := projectiveLine k
  let G := nativeHirzebruchQuotientTarget k
  let F := nativeHirzebruchBundle k h
  let πG := projectiveBundle.projection P G.obj
  let _ : IsIso πG := actual_native_projective_rank_one_projection_iso
    ((InvertibleSheaf.toFixedRankOne P).obj (InvertibleSheaf.trivial P))
  exact inv πG ≫ nativeProjectiveQuotientMap F G (nativeHirzebruchNegativeQuotient k h)

theorem actual_native_hirzebruch_negative_quotient_section
    (k : Type u) [Field k] (h : ℕ) :
    let s := nativeHirzebruchNegativeSection k h
    s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k) ∧ IsClosedImmersion s ∧
      LineBundleClass.pullback s
        (mk (projectiveBundle.twistingSheaf (projectiveLine k) (nativeHirzebruchBundle k h).obj 1)) = 1 := by
  intro s
  let P := projectiveLine k
  let G := nativeHirzebruchQuotientTarget k
  let F := nativeHirzebruchBundle k h
  let πG := projectiveBundle.projection P G.obj
  let πF := nativeHirzebruchRuling k h
  let _ : IsIso πG := actual_native_projective_rank_one_projection_iso
    ((InvertibleSheaf.toFixedRankOne P).obj (InvertibleSheaf.trivial P))
  let j := nativeProjectiveQuotientMap F G (nativeHirzebruchNegativeQuotient k h)
  have hs : s = inv πG ≫ j := rfl
  obtain ⟨hOver,hClosed,hTw⟩ := actual_native_projective_quotient_map F G
    (nativeHirzebruchNegativeQuotient k h)
  let _ : IsClosedImmersion j := hClosed
  have hL : mk (projectiveBundle.twistingSheaf P G.obj 1) =
      LineBundleClass.pullback πG (mk (InvertibleSheaf.trivial P)) :=
    actual_native_projective_invertible_twisting_class (InvertibleSheaf.trivial P)
  have hTwG : mk (projectiveBundle.twistingSheaf P G.obj 1) = 1 :=
    hL.trans ((congrArg (LineBundleClass.pullback πG)
      (show mk (InvertibleSheaf.trivial P) = (1 : LineBundleClass P) from mk_trivial)).trans
        (pullback_one πG))
  refine ⟨?_,?_,?_⟩
  · change s ≫ πF = 𝟙 P
    rw [hs,Category.assoc,hOver,IsIso.inv_hom_id]
  · rw [hs]
    infer_instance
  · rw [hs,← pullback_comp,hTw,hTwG,pullback_one]

end
end BiranII.NativeHirzebruchNegativeSection
