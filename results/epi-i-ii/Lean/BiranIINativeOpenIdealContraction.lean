import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Local base change of the genuine schematic ideal pushforward on an
actual Cartesian open chart. Thin specialization of pinned TauCeti
IdealSheaf.BaseChange, without importing its unrelated flat-rank theory. -/
namespace BiranII.NativeOpenIdealContraction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_ideal_map_cartesian_open
    {X Y T S : Scheme.{u}} (p : X ⟶ Y) [QuasiCompact p]
    (q : T ⟶ S) (u : S ⟶ Y) [IsOpenImmersion u] (l : T ⟶ X)
    (H : IsPullback q l u p) (I : X.IdealSheafData) :
    (I.map p).comap u = (I.comap l).map q := by
  let f : (I.comap l).subscheme ⟶ I.subscheme :=
    subschemeMap (I.comap l) I l (I.le_map_comap l)
  have HI : IsPullback (I.comap l).subschemeι f l I.subschemeι :=
    .of_iso_pullback ⟨(subschemeMap_subschemeι _ _ _ _).symm⟩ (I.comapIso l) (by simp) (by simp [f])
  have HP : IsPullback ((I.comap l).subschemeι ≫ q) f u (I.subschemeι ≫ p) := by
    simpa only [Category.assoc] using HI.paste_horiz H
  change (I.subschemeι ≫ p).ker.comap u = ((I.comap l).subschemeι ≫ q).ker
  symm
  ext W : 2
  rw [ideal_comap_of_isOpenImmersion,
    Scheme.ker_ideal_of_isPullback_of_isOpenImmersion (I.subschemeι ≫ p)
      ((I.comap l).subschemeι ≫ q) f u HP]

end
end BiranII.NativeOpenIdealContraction
