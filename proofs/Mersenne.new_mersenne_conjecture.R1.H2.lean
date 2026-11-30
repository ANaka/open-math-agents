import OMAReductions.R_Mersenne_new_mersenne_conjecture_R1

/-!
Shorter proper-divisor argument for the odd composite-exponent case.
Original proof and first-solve credit: ppleskov, PR 28844.
Reduction credit: PetrouilFan. The original proof follows the upstream
Formal Conjectures argument. Here any proper divisor of the exponent suffices;
its primality and the least-prime-factor estimates are unnecessary.
-/

open Mersenne in
theorem OMA.solution : OMA.R_Mersenne_new_mersenne_conjecture_R1.H2 := by
  intro p hn ho
  have hm : ¬(mersenne p).Prime := fun h => hn h.of_mersenne
  suffices ¬Nat.GivesWagstaffPrime p by
    exact ⟨fun h => (hm h.1).elim, fun h => (hm h.1).elim,
      fun h => (this h.1).elim⟩
  rintro ⟨_, hP⟩
  by_cases hp : p = 1
  · subst p; norm_num at hP
  obtain ⟨q, hd, hq, hqp⟩ := Nat.exists_dvd_of_not_prime2 (by grind [Odd.pos]) hn
  have hoq := ho.of_dvd_nat hd
  obtain ⟨s, rfl⟩ := hd
  have hs := (Nat.odd_mul.mp ho).2
  have hd : 2 ^ q + 1 ∣ 2 ^ (q * s) + 1 := by
    simpa [pow_mul] using hs.nat_add_dvd_pow_add_pow (x := 2 ^ q) (y := 1)
  have h3 : 3 ∣ 2 ^ q + 1 := by
    simpa using hoq.nat_add_dvd_pow_add_pow (x := 2) (y := 1)
  have h8 : 8 ≤ 2 ^ q := by
    apply Nat.pow_le_pow_right (i := 3) (by decide : 0 < 2)
    obtain ⟨a, ha⟩ := hoq
    omega
  have hlt : 2 ^ q < 2 ^ (q * s) := Nat.pow_lt_pow_right (by decide) hqp
  have he := Nat.mul_div_cancel' (h3.trans hd)
  exact Nat.not_prime_of_dvd_of_lt (Nat.div_dvd_div h3 hd) (by omega) (by omega) hP
