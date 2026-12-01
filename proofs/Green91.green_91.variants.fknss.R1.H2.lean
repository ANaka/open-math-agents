import OMAReductions.R_Green91_green_91_variants_fknss_R1

/-!
Shorter diagonal selection by ANaka using a decreasing neighborhood basis.
Original proof and first-solve credit: ivillar, PR 5603.
-/

open Filter Topology

theorem OMA.solution : OMA.R_Green91_green_91_variants_fknss_R1.H2 := by
  intro P hP
  obtain ⟨B, hB⟩ := (𝓝 (1 : ENNReal)).exists_antitone_basis
  choose N hN using fun k => eventually_atTop.mp ((hP k).eventually_mem (hB.mem k))
  let M (k : ℕ) := N k + k
  let k (n : ℕ) := Nat.findGreatest (fun k => M k ≤ n) n
  have hge {i n : ℕ} (h : M i ≤ n) : i ≤ k n :=
    Nat.le_findGreatest (by dsimp [M] at h; omega) h
  refine ⟨k, tendsto_atTop_atTop.mpr (fun i => ⟨M i, fun n hn => hge hn⟩), ?_⟩
  apply hB.toHasBasis.tendsto_right_iff.mpr
  intro i _
  filter_upwards [eventually_ge_atTop (M i)] with n hn
  have hk : M (k n) ≤ n := Nat.findGreatest_spec (P := fun j => M j ≤ n) (by dsimp [M] at hn; omega) hn
  exact hB.antitone (hge hn) (hN (k n) n (by dsimp [M] at hk; omega))
