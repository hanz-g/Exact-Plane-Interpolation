import BiranIISmoothMinor
import Mathlib.RingTheory.Localization.Away.Basic

/-! An arbitrary algebra derivation extends to a principal localization,
    by applying its universal property to the dual numbers. -/
namespace BiranII
noncomputable section
universe u
variable {K A B : Type u} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]

def jetAbove (f : A →ₐ[K] B) (X : Module.End K A) (h : derivationRule X) :
    A →ₐ[K] TrivSqZeroExt B B where
  toFun x := (f x,f (X x))
  map_zero' := TrivSqZeroExt.ext (map_zero f) (by change f (X 0) = 0; rw [map_zero,map_zero])
  map_one' := TrivSqZeroExt.ext (map_one f) (by
    change f (X 1) = 0
    have e := h 1 1
    rw [one_mul,mul_one,one_mul] at e
    have hz : X 1 = 0 := (add_left_cancel ((add_zero (X 1)).trans e)).symm
    rw [hz,map_zero])
  map_add' a b := TrivSqZeroExt.ext (map_add f a b) (by
    change f (X (a+b)) = f (X a) + f (X b)
    rw [map_add,map_add])
  map_mul' a b := TrivSqZeroExt.ext (map_mul f a b) (by
    change f (X (a*b)) = f a * f (X b) + f (X a) * f b
    rw [h,map_add,map_mul,map_mul,add_comm])
  commutes' c := by
    apply TrivSqZeroExt.ext
    · exact f.commutes _
    · change f (X (algebraMap K A c)) = 0
      have e := h 1 1
      rw [one_mul,mul_one,one_mul] at e
      have hz : X 1 = 0 := (add_left_cancel ((add_zero (X 1)).trans e)).symm
      rw [Algebra.algebraMap_eq_smul_one,map_smul,hz,smul_zero,map_zero]

theorem extend_derivation (B : Type u) [CommRing B] [Algebra K B] [Algebra A B]
    [IsScalarTower K A B] (c : A) [IsLocalization.Away c B]
    (X : Module.End K A) (h : derivationRule X) :
    ∃ D : Module.End K B, derivationRule D ∧
      ∀ t : A, D (algebraMap A B t) = algebraMap A B (X t) := by
  let F := jetAbove (Algebra.algHom K A B) X h
  have hc : IsUnit (F c) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    (IsLocalization.map_units B (⟨c,Submonoid.mem_powers _⟩ : Submonoid.powers c))
  let G : B →ₐ[K] TrivSqZeroExt B B := IsLocalization.Away.liftAlgHom c hc
  have e (a : A) : G (algebraMap A B a) = F a := by
    unfold G
    rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
    rfl
  have b : (TrivSqZeroExt.fstHom K B B).comp G = AlgHom.id K B := by
    apply IsLocalization.algHom_ext (Submonoid.powers c)
    apply AlgHom.ext
    intro a
    change (G (algebraMap A B a)).fst = _
    rw [e]
    rfl
  have g (a : B) : (G a).fst = a := DFunLike.congr_fun b a
  refine ⟨firstCoefficient G,?_,fun a => congrArg TrivSqZeroExt.snd (e a)⟩
  intro s t
  change (G (s*t)).snd = (G s).snd*t + s*(G t).snd
  rw [map_mul]
  change (G s).fst * (G t).snd + (G s).snd * (G t).fst = _
  rw [g,g,add_comm]
end
end BiranII
