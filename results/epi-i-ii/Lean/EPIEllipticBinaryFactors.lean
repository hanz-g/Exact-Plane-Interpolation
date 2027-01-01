import EPIEllipticBinaryConstant

/-! Products of paired columns inherit parity, reflection and exchange without a choice of theta roots. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}


structure Coupled (t n : ℕ) (a : ℤ) (f F : ℤ → P₀) : Prop where
  decay : Decay f
  other : Decay F
  parity : Parity a f
  even : ∀ d, f (-d) = f d
  slide : Slide t n f F

theorem Coupled.mul (x : Coupled t n a f F) (y : Coupled t m b g G) :
    Coupled t (n+m) (a+b) (conv f g) (conv F G) :=
  ⟨x.decay.conv y.decay,x.other.conv y.other,x.parity.conv y.parity,
    conv_even x.even y.even,x.slide.conv y.slide x.decay y.decay x.other y.other⟩

theorem one_coupled (t : ℕ) : Coupled t 0 0 (spike K) (spike K) := by
  refine ⟨spike_decay,spike_decay,?_,fun d => ?_,spike_slide _⟩
  · intro d h
    have e : d ≠ 0 := by rintro rfl; simp at h
    simp [spike,e]
  simp [spike]

theorem atom_coupled (q : 0 < t) (a : ℤ) : Coupled t 1 a (atom K t a) (atom K t (1-a)) :=
  ⟨atom_decay q _,atom_decay q _,atom_parity _ _,atom_even _ _,exchange _ _⟩

end
end EPI.Elliptic.Binary
