import EPIPaperIAlgebraicGermSquare

/-! A polynomial fiber with one distinguished base coordinate. The target may be nonzero to freeze the extra coordinates. -/
namespace EPI.Incidence.Coble.AlgebraicGerm
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Implicit
open EPI.Incidence.Coble.MarkedSmooth
open IsLocalRing
universe u
variable {K : Type u} [Field K] {ι κ : Type}
variable {F : κ → Expression ι} {x : ι → K}

open MarkedSlice
attribute [local instance] RingHom.ker_isPrime
variable {A : Type u} [CommRing A]

abbrev Pol (K : Type u) [Field K] (ι : Type) := MvPolynomial (Option ι) K

def put (φ : K →+* A) (t : A) (z : ι → A) : Pol K ι →+* A :=
  MvPolynomial.eval₂Hom φ (coordinates t z)

def center (x : ι → K) := put (RingHom.id K) 0 x

def baseVar (K : Type u) [Field K] (ι : Type) : Pol K ι := MvPolynomial.X none
def unknown (K : Type u) [Field K] (i : ι) : Pol K ι := MvPolynomial.X (some i)

theorem put_base (φ : K →+* A) (t : A) (z : ι → A) :
    put φ t z (baseVar K ι) = t := MvPolynomial.eval₂Hom_X' ..

theorem put_var (φ : K →+* A) (t : A) (z : ι → A) (i : ι) :
    put φ t z (unknown K i) = z i := MvPolynomial.eval₂Hom_X' ..

theorem put_c (φ : K →+* A) (t : A) (z : ι → A) (a : K) :
    put φ t z (MvPolynomial.C a) = φ a := MvPolynomial.eval₂Hom_C ..

theorem center_onto (x : ι → K) : Function.Surjective (center x) :=
  fun a => ⟨MvPolynomial.C a,put_c ..⟩

def constraint (F : κ → Expression ι) (x : ι → K) (i : κ) : Pol K ι :=
  run F (baseVar K ι) (unknown K) i - MvPolynomial.C (run F 0 x i)

abbrev relations (F : κ → Expression ι) (x : ι → K) :=
  Ideal.span (Set.range (constraint F x))

theorem constraint_value (φ : K →+* A) (t : A) (z : ι → A) (i : κ) :
    put φ t z (constraint F x i) = run F t z i - φ (run F 0 x i) := by
  rw [constraint,map_sub,put_c,run,Implicit.evaluate_map,put_base]
  have h : put φ t z ∘ unknown K = z := funext (put_var φ t z)
  rw [h]
  rfl

end
end EPI.Incidence.Coble.AlgebraicGerm
