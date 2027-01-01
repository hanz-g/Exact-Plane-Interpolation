import EPIEllipticMinimum

/-! The two Tate translations and interchange give exactly the two cosets, with no stabilizer multiplicity. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

def Translated (n : ℕ) (h v : ℤ) (d : ℕ) (u : ℤ) (e : ℕ) : Prop :=
  ∃ a b : ℤ, u = v+(a+b)*h ∧
    ((e:ℤ) = d+(a-b)*n ∨ -(e:ℤ) = d+(a-b)*n)

theorem Orbit.translated (g : Orbit n h v d u e) : Translated n h v d u e := by
  rcases g with ⟨⟨k,rfl⟩,f⟩|⟨⟨k,rfl⟩,f⟩
  · rcases f with ⟨t,q⟩|⟨t,q⟩
    · exact ⟨k+t,k-t,by ring,Or.inl (by linarith)⟩
    · exact ⟨k-t,k+t,by ring,Or.inr (by linarith)⟩
  · rcases f with ⟨t,q⟩|⟨t,q⟩
    · exact ⟨k-1-t,k+t,by ring,Or.inr (by linarith)⟩
    · exact ⟨k-1+t,k-t,by ring,Or.inl (by linarith)⟩

theorem Translated.orbit (g : Translated n h v d u e) : Orbit n h v d u e := by
  obtain ⟨a,b,rfl,z⟩ := g
  rcases Int.even_or_odd (a+b) with ⟨k,s⟩|⟨k,s⟩
  · left
    refine ⟨⟨k,by rw [s]; ring⟩,?_⟩
    have w : a-b = 2*(k-b) := by omega
    rw [w] at z
    rcases z with r|r
    · exact Or.inl ⟨k-b,by linarith⟩
    · exact Or.inr ⟨b-k,by linarith⟩
  · right
    refine ⟨⟨k+1,by rw [s]; ring⟩,?_⟩
    have w : a-b = 2*(k-b)+1 := by omega
    rw [w] at z
    rcases z with r|r
    · exact Or.inr ⟨k-b+1,by linarith⟩
    · exact Or.inl ⟨b-k-1,by linarith⟩

theorem Orbit.symm (g : Orbit n h v d u e) : Orbit n h u e v d := by
  apply Translated.orbit
  obtain ⟨a,b,rfl,i|i⟩ := g.translated
  · exact ⟨-a,-b,by ring,Or.inl (by linarith)⟩
  · exact ⟨-b,-a,by ring,Or.inr (by linarith)⟩

theorem Orbit.trans {w : ℤ} {f : ℕ} (g : Orbit n h v d u e) (t : Orbit n h u e w f) :
    Orbit n h v d w f := by
  apply Translated.orbit
  obtain ⟨a,b,rfl,r⟩ := g.translated
  obtain ⟨c,k,rfl,s⟩ := t.translated
  rcases r with r|r
  · refine ⟨a+c,b+k,by ring,?_⟩
    rcases s with s|s
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · refine ⟨a+k,b+c,by ring,?_⟩
    rcases s with s|s
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

end
end EPI.Elliptic
