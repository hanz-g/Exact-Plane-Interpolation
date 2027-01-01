import EPIEllipticTateLineUniqueCoefficients

/-! Coefficient comparison converts a reversal of scalar functions outside a finite set to simultaneous identities for all Laurent indices. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

variable {n : ℕ} {x : ℤ} {r : Kˣ} {B : Fin (n+1) → Kˣ → K}


def Mirrored (q r : Kˣ) (x : ℤ) (A : Fin (n+1) → ℤ → K) : Prop :=
  ∀ i j, A i.rev (j+(i.val:ℤ)-x) = (-1:K)^n * (r:K) * (q:K)^j * A i j

def Expansion (hq : ‖(q : K)‖ < 1) (c : Kˣ) (d : ℕ) (F : Kˣ → K) (A : ℤ → K) : Prop :=
  ∃ (hd : 0 < d) (f : Space q c d), f.val = A ∧ ∀ u, value hq hd u f = F u

omit [IsUltrametricDist K] in
theorem Represents.expand (f : Represents hq c d F) :
    ∃ A, Expansion hq c d F A := by
  obtain ⟨p,f,s⟩ := f
  exact ⟨f.val,p,f,rfl,s⟩

omit [IsUltrametricDist K] in
theorem Expansion.trivial {A : ℤ → K} (f : Expansion hq c d F A) (e : A = 0) : F = 0 := by
  obtain ⟨p,f,a,s⟩ := f
  have k : f = 0 := Subtype.ext (a.trans e)
  exact funext fun z => (s z).symm.trans (by rw [k,map_zero]; rfl)

theorem mirrored (hq : ‖(q : K)‖ < 1) {m : Fin (n+1) → Kˣ} {A : Fin (n+1) → ℤ → K}
    (f : ∀ i, Expansion (sq_lt hq) (m i) d (B i) (A i))
    (s : Finset (Point (q^2)))
    (e : ∀ i z, cl (q^2) z ∉ s →
      ((-1:K)^n * (r:K)) * B i (q*z) = ↑(z^(x-(i.val:ℤ))) * B i.rev z) :
    Mirrored q r x A := by
  intro i j
  obtain ⟨hd,F,hf,kf⟩ := f i
  obtain ⟨_,G,hg,kg⟩ := f i.rev
  let w := (-1:K)^n * (r:K)
  have h := compare (sq_lt hq) hd (w • F) G s q 1 (x-i.val) (fun z hz => by
    rw [map_smul,smul_eq_mul,kf,kg,one_mul]; exact e i z hz) j
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,hf,hg,one_mul,
    Units.val_zpow_eq_zpow_val,show j-(x-i.val) = j+i.val-x by omega] at h
  rw [← h]
  dsimp [w]
  ring

end
end EPI.Elliptic.TateLine
