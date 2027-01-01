import EPI.FastContactsCompare

/-! The quotient frame remains invertible at the two endpoints of the normalization. The seam direction here maps to the infinite quotient value. -/
namespace EPI.Incidence.Coble.FastContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

open FastCurve
variable {b₀ b₁ : Bool} {Y : Fin 2 → Bin K}

variable {q₀ : Bin K} {r₀ s₀ : K} {k₀ k₁ : K} {j₀ j₁ : Fin 11}

variable {M : Frame K} {ν : Fin 2 → K}

theorem rescale_ruling (t₀ : eval ν (axis K)*b - a*eval ν (conic K) ≠ 0)
    (n : t ≠ 0) (c : k₀ ≠ 0)
    (l : ∀ x y, k₀ * Bridge.atPair x (t*y) q₀ = Bridge.atPair
      (eval ν (axis K)*x + a*y) (eval ν (conic K)*x + b*y) (splitForm x₀)) :
    ∃ M, Ruling x₀ ν q₀ M := by
  have u : eval ν (axis K)*(b*t⁻¹) - (a*t⁻¹)*eval ν (conic K) ≠ 0 := by
    rw [show eval ν (axis K)*(b*t⁻¹) - (a*t⁻¹)*eval ν (conic K) =
      (eval ν (axis K)*b - a*eval ν (conic K))*t⁻¹ by ring]
    exact mul_ne_zero t₀ (inv_ne_zero n)
  refine ⟨⟨_,_,_,_,u⟩,rfl,rfl,k₀,1,c,one_ne_zero,fun v w => ?_⟩
  dsimp only [Frame.left,Frame.right]
  rw [one_mul,mul_assoc a,mul_assoc b,← l,mul_inv_cancel_left₀ n]

theorem endpoint_ruling [CharZero K] (e : FieldOfDefinition →+* K)
    (s : Seed (point e) W R₀) (l : Aligned (point e) f)
    (p : atNode (point e) ∘ G₀ = profile (point e) f R₀)
    (o : ∀ j : Levels, G₀ j ∈ markedIdeal (0,0) ^ (1+2*j.val))
    (ax : eval ν (axis K) = 0) (h : z 0 = 0)
    (y : ![eval ν (Image.U (point e)),eval ν (Image.W (point e))] = t • ray i (z 1))
    (nz : eval ν (Image.V (point e) 0) ≠ 0) (a : eval ν (Cusp.finite (point e)) ≠ 0)
    (b : t ≠ 0) : ∃ M, Ruling (point e) ν (fiberAt z (firstLayer i G₀)) M := by
  obtain ⟨Q,v⟩ := l.divisible
  exact rescale_ruling ((determinant v ν).symm ▸ pow_ne_zero 2 a)
    (mul_ne_zero (pow_ne_zero 2 b) (pow_ne_zero 4 nz)) (mul_ne_zero a b)
    (first_identity e s l v p o ax h y nz)

theorem Ruling.no_endpoint (d : Ruling x₀ ν q₀ M) (b : eval ν (axis K) = 0)
    (j : Fin 11) : ¬ Hit x₀ M 1 0 j := by
  intro h
  exact hit_ne h (Or.inl one_ne_zero) (by simp [Frame.left,d.axis_eq,b])

theorem first_ruling [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (s : Seed (point e) W R₀) (l : Equation (point e) F)
    (a : Aligned (point e) (direction u (affine F)))
    (k : Center (point e) (affine F) u W G₀)
    (h : z 0 = 0) (b : eval z (strict (0,0) i 2 (affine F)) = 0) :
    ∃ v M, Ruling (point e) (branch (point e) (none,v))
      (fiberAt z (firstLayer i (recentered F u W G₀))) M := by
  have n := Seam.node e l
  have o (j : Levels) : recentered F u W G₀ j ∈ markedIdeal (0,0) ^ (1+2*j.val) :=
    (k.jets j).remainder
  have p := row_profile n s (direction u (affine F)) G₀
  rw [first_cone n h] at b
  rcases at_origin_directions n (ray_ne _ _) b with ⟨t,y,d⟩|⟨t,y,d⟩
  · refine ⟨false,endpoint_ruling e s a p o (ν:=![0,1]) (by simp [axis]) h (t:=t) ?_
      (by rw [v_start];exact (opens e).base)
      (by rw [(endpoints_finite _).1];exact pairs_ne e) y⟩
    simpa [Image.U,Image.W,map_ofNat] using d
  refine ⟨true,endpoint_ruling e s a p o (ν:=![1,0]) (by simp [axis]) h (t:=t) ?_
    (by rw [v_end];exact one_ne_zero) (by rw [(endpoints_finite _).2];exact one_ne_zero) y⟩
  simpa [Image.U,Image.W,map_ofNat] using d

end
end EPI.Incidence.Coble.FastContacts
