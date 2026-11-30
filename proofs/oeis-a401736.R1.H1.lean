import OMAReductions.R_oeis_a401736_R1

/-!
First Lean proof of the band-domination step, by ANaka.
Sequence: Alper Ferudun. Reduction and square-avoidance lemma: DevinWatson, PR 117273.
The classical Gallai-Witt theorem is applied inside the additive cone
x <= y <= 2*x. Shifting it by (1,1) places it in the strict band.
The four points (2,3), (3,3), (2,4), (3,4) form a square in that cone;
a monochromatic homothetic copy contradicts square avoidance.
This proves only H1, not unboundedness on the diagonal (H2).
-/

open OMA.S_oeis_a401736 OMA.R_oeis_a401736_R1

namespace OMA.Band

def cone : AddSubmonoid (ℕ × ℕ) where
  carrier := {p | p.1 ≤ p.2 ∧ p.2 ≤ 2 * p.1}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    change a.1 + b.1 ≤ a.2 + b.2 ∧ a.2 + b.2 ≤ 2 * (a.1 + b.1)
    omega

theorem unbounded (c : ℕ) : ∃ u v : ℕ, u ≤ v ∧ v < 2 * u ∧ c < color u v := by
  classical
  by_contra! h
  have bound (p : cone) : color (p.val.1 + 1) (p.val.2 + 1) ≤ c := by
    have hp : p.val.1 ≤ p.val.2 ∧ p.val.2 ≤ 2 * p.val.1 := p.property
    exact h _ _ (by omega) (by omega)
  let C : cone → Fin (c + 1) := fun p =>
    ⟨color (p.val.1 + 1) (p.val.2 + 1), Nat.lt_succ_of_le (bound p)⟩
  let p00 : cone := ⟨(2, 3), by change 2 ≤ 3 ∧ 3 ≤ 2 * 2; omega⟩
  let p10 : cone := ⟨(3, 3), by change 3 ≤ 3 ∧ 3 ≤ 2 * 3; omega⟩
  let p01 : cone := ⟨(2, 4), by change 2 ≤ 4 ∧ 4 ≤ 2 * 2; omega⟩
  let p11 : cone := ⟨(3, 4), by change 3 ≤ 4 ∧ 4 ≤ 2 * 3; omega⟩
  obtain ⟨a, ha, b, k, hk⟩ := Combinatorics.exists_mono_homothetic_copy
    ({p00, p10, p01, p11} : Finset cone) C
  have e00 := congrArg Fin.val (hk p00 (by simp))
  have e10 := congrArg Fin.val (hk p10 (by simp))
  have e01 := congrArg Fin.val (hk p01 (by simp))
  have e11 := congrArg Fin.val (hk p11 (by simp))
  change color (a * 2 + b.val.1 + 1) (a * 3 + b.val.2 + 1) = k.val at e00
  change color (a * 3 + b.val.1 + 1) (a * 3 + b.val.2 + 1) = k.val at e10
  change color (a * 2 + b.val.1 + 1) (a * 4 + b.val.2 + 1) = k.val at e01
  change color (a * 3 + b.val.1 + 1) (a * 4 + b.val.2 + 1) = k.val at e11
  apply color_spec (a * 3 + b.val.1 + 1) (a * 4 + b.val.2 + 1) a ha (by omega) (by omega)
  have ex : a * 3 + b.val.1 + 1 - a = a * 2 + b.val.1 + 1 := by omega
  have ey : a * 4 + b.val.2 + 1 - a = a * 3 + b.val.2 + 1 := by omega
  rw [ex, ey]
  exact ⟨e01.trans e11.symm, e10.trans e11.symm, e00.trans e11.symm⟩

end OMA.Band

theorem OMA.solution : OMA.R_oeis_a401736_R1.H1 := by
  intro x y _
  obtain ⟨u, v, huv, hv, hc⟩ := OMA.Band.unbounded (color x y)
  exact ⟨u, v, huv, hv, hc.le⟩
