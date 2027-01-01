import EPIPaperIAlgebraicGermLocalSolution

/-! The local ring of the smooth affine curve injects into the formal disk, with the distinguished coordinate as uniformizer. -/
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

open PowerSeries
variable {y : ι → PowerSeries K}

abbrev germ {F : κ → Expression ι} {x : ι → K} (ρ : RingAt F x →+* K) :
    Pol K ι →+* Local ρ :=
  (algebraMap (RingAt F x) (Local ρ)).comp (toRing F x)

structure Parametrized (F : κ → Expression ι) (x : ι → K) (y : ι → PowerSeries K)
    (ρ : RingAt F x →+* K) (σ : Local ρ →+* PowerSeries K) : Prop where
  point : ∀ a, ρ (toRing F x a) = center x a
  smooth : Algebra.IsSmoothAt K (RingHom.ker ρ)
  regular : IsRegularLocalRing (Local ρ)
  dimension : ringKrullDim (Local ρ) = 1
  domain : IsDomain (Local ρ)
  dvr : @IsDiscreteValuationRing (Local ρ) _ domain
  parameter : maximalIdeal (Local ρ) = Ideal.span {germ ρ (baseVar K ι)}
  injective : Function.Injective σ
  expansion : ∀ a, σ (germ ρ a) = put C X y a
  residue : ∀ a, constantCoeff (σ a) = MarkedSmooth.value ρ a

theorem parametrize [Fintype ι] [Fintype κ] [PerfectField K]
    (h : Function.Bijective (differential F x))
    (b : run F X y = C ∘ run F 0 x) (c : constantCoeff ∘ y = x) :
    ∃ ρ σ, Parametrized F x y ρ σ := by
  obtain ⟨ρ,p,s,r,d,_⟩ := curve h
  obtain ⟨φ,q,e⟩ := solution_map b c ρ p
  obtain ⟨σ,t,z⟩ := localize ρ φ e
  have v : ∀ a, σ (germ ρ a) = put C X y a := fun a => (t _).trans (q a)
  have a : σ (germ ρ (baseVar K ι)) = X := (v _).trans (put_base ..)
  have u (l) (k : IsUnit (σ l)) : IsUnit l := by
    have g : Function.Surjective ρ := by
      intro w
      obtain ⟨i,rfl⟩ := center_onto x w
      exact ⟨_,p i⟩
    apply MarkedSmooth.unit ρ _ g
    rw [← z]
    exact isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp k)
  have m := parameter d u a
  have i := injective m a
  have D := Function.Injective.isDomain σ i
  exact ⟨ρ,σ,p,s,r,d,D,valuation d D,m,i,v,z⟩

end
end EPI.Incidence.Coble.AlgebraicGerm
