import BiranIIEtalePoint
import Mathlib.Algebra.Algebra.Prod

/-! Instead of assuming étale coordinates, begin with ordinary
    infinitesimal smoothness. Lift a derivation at a point by the
    square-zero extension A[ε] → A ×_K K[ε]. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

def smoothLift (K A : Type u) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∀ {B C : Type u} [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (π : B →ₐ[K] C), Function.Surjective π →
    (∀ b c : B, π b = 0 → π c = 0 → b*c = 0) →
    ∀ p : A →ₐ[K] C, ∃ f : A →ₐ[K] B, ∀ a, π (f a) = p a

variable (p : A →ₐ[K] K)

def dualEval : TrivSqZeroExt A A →ₐ[K] TrivSqZeroExt K K where
  toFun z := (p z.fst,p z.snd)
  map_add' a b := TrivSqZeroExt.ext (map_add p a.fst b.fst) (map_add p a.snd b.snd)
  map_zero' := TrivSqZeroExt.ext (map_zero p) (map_zero p)
  map_one' := TrivSqZeroExt.ext (map_one p) (map_zero p)
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul p a.fst b.fst
    change p (a.fst * b.snd + a.snd * b.fst) = p a.fst * p b.snd + p a.snd * p b.fst
    rw [map_add,map_mul,map_mul]
  commutes' r := TrivSqZeroExt.ext (p.commutes r) (map_zero p)

def residueFamily : TrivSqZeroExt A A →ₐ[K] A × TrivSqZeroExt K K :=
  (TrivSqZeroExt.fstHom K A A).prod (dualEval p)

theorem family_nil (b c : TrivSqZeroExt A A)
    (hb : (residueFamily p).rangeRestrict b = 0)
    (hc : (residueFamily p).rangeRestrict c = 0) : b*c = 0 := by
  have h : b.fst = 0 := congrArg Prod.fst (congrArg Subtype.val hb)
  have k : c.fst = 0 := congrArg Prod.fst (congrArg Subtype.val hc)
  apply TrivSqZeroExt.ext
  · change b.fst * c.fst = 0
    rw [h,zero_mul]
  · change b.fst * c.snd + b.snd * c.fst = 0
    rw [h,k,zero_mul,mul_zero,add_zero]

end
end BiranII
