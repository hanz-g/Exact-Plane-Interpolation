import EPIEllipticTateLineLocalColumns

/-! The coefficient identities hold on the cover and in the local ring by applying one change of basis to the product of the two rings. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

open PowerSeries
local notation "P₀" => PowerSeries K

open Homogeneous
variable {n N : ℕ} {l r L R δ : PowerSeries K}
  {v : Fin (n+1) → Kˣ → K} {T : Fin (n+1) → PowerSeries K}
  {J : Disc (sq_lt hq) p}


def projF (K : Type*) [NormedField K] :
    ((Kˣ → K) × PowerSeries K) →+* (Kˣ → K) where
  toFun f := f.1
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

def projT (K : Type*) [NormedField K] :
    ((Kˣ → K) × PowerSeries K) →+* PowerSeries K where
  toFun f := f.2
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

def inputWeight (q p a : Kˣ) (N i : ℕ) := ((a⁻¹^2*q^N)/((p^2)⁻¹)^i)

omit [IsUltrametricDist K] in
theorem Columns.change (c : Columns (hq:=hq) J l r L R) (hn : 0 < N)
    (h : ∀ i, J.sys.has (inputWeight q p a N i.val) (2*N) (v i,T i))
    (i : Fin (n+1)) : J.sys.has (weight q a N i.val) (2*N+n)
        (numerator q p v i,changeBasis L R (-l) (-r) T i) := by
  let x : Fin (n+1) → ((Kˣ → K) × P₀) := fun i => (v i,T i)
  let w := changeBasis (left q p,L) (right q p,R) (-(left q 1,l)) (-(right q 1,r)) x
  have hw : J.sys.has (weight q a N i.val) (2*N+n) (w i) :=
    J.sys.row_change (a:=a⁻¹^2*q^N) (v:=x) (by omega) c.shifted c.shifted'
      c.first c.second h i
  have hf : (fun i => (w i).1) = numerator q p v := by
    exact change_transfer (projF K) (left q p,L) (right q p,R) (-(left q 1,l)) (-(right q 1,r)) x
  have hg : (fun i => (w i).2) = changeBasis L R (-l) (-r) T := by
    exact change_transfer (projT K) (left q p,L) (right q p,R) (-(left q 1,l)) (-(right q 1,r)) x
  rw [← hf,← hg]
  exact hw

omit [IsUltrametricDist K] in
theorem Inputs.paired (h : Inputs hq p a N v) : Paired q (TateLine.numerator q p v) := by
  intro i
  exact ⟨i.rev,a,-(N:ℤ)-(i.rev.val:ℤ),fun z => by rw [h.swap,Fin.rev_rev]⟩

end
end EPI.Elliptic.TateLine
