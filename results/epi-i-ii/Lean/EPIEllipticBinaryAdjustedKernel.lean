import EPIEllipticBinaryTorusRows

/-! A balanced unit determinant detects individual binary recurrences, before any deletion or extension of the prescribed jet list. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable [CharZero K]
variable {P : (LaurentSeries K)ˣ} {ξ : PowerSeries K}
    {U : Fin (n+1) → PowerSeries (LaurentSeries K)}
    {Y : PowerSeries (PowerSeries (LaurentSeries K))}
open Matrix
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {D : Coble.Div} {l : ℕ → ℤ} (s : Torus K D)


open scoped Classical


def UnitTest (s : Torus K D) (n : ℕ) (l : ℕ → ℤ) :=
  IsUnit (full n ((n:ℤ)-2*(numbers D).x) ((n:ℤ)-(numbers D).x)
    l (s.factor n) s.trace).det

theorem adjusted_kernel (b : Balanced n ((n:ℤ)-2*(numbers D).x) l) (p : 0 < n)
    (d : UnitTest s n l) (x : s.characters n)
    (v : FlatJet n l (fun j => coeff j (s.germ n x.val))) : x = 0 := by
  let V := rawSpace n ((n:ℤ)-2*(numbers D).x) ((n:ℤ)-(numbers D).x)
    l (s.factor n) s.root s.trace
  have g : x.val ∈ V := by
    unfold V rawSpace
    rw [s.twist_eq]
    exact ⟨x.property,((s.represents b p (c:=x.val) x.property).vanish l).mpr v⟩
  obtain ⟨e⟩ := raw_equivalence b (N:=(n:ℤ)-(numbers D).x) (by ring)
    p (s.factor n) s.root s.trace l
  have k := LinearMap.ker_eq_bot.mpr (table_bijective d (includePS K)).injective
  have w : (⟨x.val,g⟩ : V) = 0 := by
    apply e.injective
    rw [map_zero]
    apply Subtype.ext
    have y := (e ⟨x.val,g⟩).property
    exact k.le y
  have z := congrArg (fun v : V => v.val) w
  exact Subtype.ext z

theorem binary_kernel (b : Balanced n ((n:ℤ)-2*(numbers D).x) l) (p : 0 < n)
    (d : UnitTest s n l) (x : univariate s n)
    (v : ∀ i : Fin (n+1), ∀ k : ℕ, (k:ℤ) < l i → coeff k (binaryRows s x i) = 0) :
    x = 0 := by
  apply (asCharacters s b p).injective
  rw [map_zero]
  apply adjusted_kernel s b p d
  intro j hj k hk
  rw [← as_rows s b p] at v
  exact v ⟨j,by omega⟩ k hk

end
end EPI.Elliptic.Binary
