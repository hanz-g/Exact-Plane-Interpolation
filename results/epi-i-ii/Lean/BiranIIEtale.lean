import BiranIICoordinates
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! The infinitesimal lifting criterion for the two coordinates.
    Test it on dual-number extensions over either a point or the ring. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

def etaleCoordinates (K : Type u) [Field K] [Algebra K A] (x y : A) : Prop :=
  ∀ {B C : Type u} [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (π : B →ₐ[K] C), Function.Surjective π →
    (∀ b c : B, π b = 0 → π c = 0 → b*c = 0) →
    ∀ (p : A →ₐ[K] C) (b c : B), π b = p x → π c = p y →
    ∃! f : A →ₐ[K] B, (∀ a, π (f a) = p a) ∧ f x = b ∧ f y = c

theorem dual_lift {x y : A} (e : etaleCoordinates K x y)
    {B : Type u} [CommRing B] [Algebra K B] (p : A →ₐ[K] B) (a b : B) :
    ∃! f : A →ₐ[K] TrivSqZeroExt B B,
      (∀ t, (f t).fst = p t) ∧ f x = (p x,a) ∧ f y = (p y,b) := by
  refine e (TrivSqZeroExt.fstHom K B B) (fun z => ⟨(z,0),rfl⟩)
    ?_ p (p x,a) (p y,b) rfl rfl
  intro v w hv hw
  change v.fst = 0 at hv
  change w.fst = 0 at hw
  apply TrivSqZeroExt.ext
  · change v.fst * w.fst = 0
    rw [hv,zero_mul]
  · change v.fst * w.snd + v.snd * w.fst = 0
    rw [hv,hw,zero_mul,mul_zero,add_zero]

def firstCoefficient (f : A →ₐ[K] TrivSqZeroExt A A) : Module.End K A where
  toFun a := (f a).snd
  map_add' a b := by rw [map_add,TrivSqZeroExt.snd_add]
  map_smul' c a := by rw [map_smul,TrivSqZeroExt.snd_smul]; rfl

theorem etale_derivation {x y : A} (e : etaleCoordinates K x y) (a b : A) :
    ∃ D : Module.End K A, derivationRule D ∧ D x = a ∧ D y = b := by
  obtain ⟨f,⟨g,h,j⟩,_⟩ := dual_lift e (AlgHom.id K A) a b
  refine ⟨firstCoefficient f,?_,congrArg TrivSqZeroExt.snd h,
    congrArg TrivSqZeroExt.snd j⟩
  intro s t
  change (f (s*t)).snd = (f s).snd*t + s*(f t).snd
  rw [map_mul]
  change (f s).fst * (f t).snd + (f s).snd * (f t).fst = _
  rw [g,g,AlgHom.id_apply,AlgHom.id_apply,add_comm]

end
end BiranII
