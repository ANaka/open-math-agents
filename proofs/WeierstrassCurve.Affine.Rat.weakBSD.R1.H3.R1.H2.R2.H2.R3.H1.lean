import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R3
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
Elementary proof that the L-series of any elliptic curve over `ℚ` converges absolutely at `s = 4`.
-/

open ArithmeticFunction Complex IsDedekindDomain NumberField Polynomial PowerSeries

namespace OMA_L4

lemma card_res (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  exact (Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
    PadicInt.residueField).toEquiv).trans (by simp)

lemma inv_poly_bound {a b : ℤ} {M : ℝ} (hM : 1 ≤ M)
    (ha : |(a : ℝ)| ≤ M) (hb : |(b : ℝ)| ≤ M) :
    let p : Polynomial ℤ := 1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2
    ∀ k : ℕ, |((PowerSeries.coeff k (PowerSeries.invOfUnit (p : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤ (2 * M) ^ k := by
  intro p
  set g : PowerSeries ℤ := PowerSeries.invOfUnit (p : PowerSeries ℤ) 1
  have hp : (p : PowerSeries ℤ) = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 := by
    simp only [p, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C]
  have h1 : g * (p : PowerSeries ℤ) = 1 := invOfUnit_mul _ 1 (by simp [hp])
  have hg : g = 1 + PowerSeries.C a * (PowerSeries.X * g) - PowerSeries.C b * (PowerSeries.X ^ 2 * g) := by
    rw [hp] at h1; linear_combination h1
  have h0 : PowerSeries.coeff 0 g = 1 := by
    rw [coeff_zero_eq_constantCoeff]; exact constantCoeff_invOfUnit _ 1
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · simp [h0]
    · have h1' := congr_arg (PowerSeries.coeff 1) hg
      simp only [map_sub, map_add, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, zero_add,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul',
        show ¬(2 ≤ 1) by omega, mul_zero, sub_zero, h0, mul_one] at h1'
      rw [h1', pow_one]; linarith
    · have hk := congr_arg (PowerSeries.coeff (k + 2)) hg
      simp only [map_sub, map_add, PowerSeries.coeff_one, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
        and_false, ↓reduceIte, zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_X_pow_mul] at hk
      have hih1 := ih (k + 1) (by omega)
      have hih0 := ih k (by omega)
      rw [hk, Int.cast_sub, Int.cast_mul, Int.cast_mul]
      calc |(a : ℝ) * ((PowerSeries.coeff (k + 1) g : ℤ) : ℝ) -
              (b : ℝ) * ((PowerSeries.coeff k g : ℤ) : ℝ)|
          ≤ |(a : ℝ)| * |((PowerSeries.coeff (k + 1) g : ℤ) : ℝ)| +
              |(b : ℝ)| * |((PowerSeries.coeff k g : ℤ) : ℝ)| := by
                simpa [abs_mul] using abs_sub ((a : ℝ) * _) ((b : ℝ) * _)
        _ ≤ M * (2 * M) ^ (k + 1) + M * (2 * M) ^ k := by gcongr
        _ ≤ (2 * M) ^ (k + 2) := by
            have e1 : M * (2 * M) ^ (k + 1) + M * (2 * M) ^ k = (2 * M ^ 2 + M) * (2 * M) ^ k := by ring
            have e2 : (2 * M) ^ (k + 2) = (4 * M ^ 2) * (2 * M) ^ k := by ring
            rw [e1, e2]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

lemma card_point_le {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve.Affine F) :
    1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let y₀ : F → F := fun x => if h : ∃ y : F, W.Equation x y then h.choose else 0
  let emb : W.Point → Option (F × Bool) := fun P =>
    match P with
    | .zero => none
    | .some x y _ => some (x, decide (y = y₀ x))
  have hemb : Function.Injective emb := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · simp [emb] at h
    · simp [emb] at h
    · simp only [emb, Option.some.injEq, Prod.mk.injEq, decide_eq_decide] at h
      obtain ⟨rfl, hb⟩ := h
      have hex : ∃ y : F, W.Equation x₁ y := ⟨y₁, h₁.1⟩
      have hy₀ : W.Equation x₁ (y₀ x₁) := by dsimp only [y₀]; rw [dif_pos hex]; exact hex.choose_spec
      refine (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨rfl, ?_⟩
      by_cases h1 : y₁ = y₀ x₁
      · exact h1.trans (hb.mp h1).symm
      · have h2 : y₂ ≠ y₀ x₁ := fun h2 => h1 (hb.mpr h2)
        have he1 := (W.Y_eq_of_X_eq h₁.1 hy₀ rfl).resolve_left h1
        have he2 := (W.Y_eq_of_X_eq h₂.1 hy₀ rfl).resolve_left h2
        exact he1.trans he2.symm
  have hfin : Finite W.Point := Finite.of_injective emb hemb
  refine ⟨Nat.card_pos, ?_⟩
  have hle := Nat.card_le_card_of_injective emb hemb
  simpa [Nat.card_eq_fintype_card, mul_comm] using hle

lemma loc_props (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    let q := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
    let f := (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
    (∀ n : ℕ, |(f n : ℝ)| ≤ (n : ℝ) ^ 2) ∧ (∀ n : ℕ, f n ≠ 0 → ∃ k : ℕ, q ^ k = n) := by
  intro q f
  have hq_eq : q = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := card_res v
  have hq_prime : q.Prime := hq_eq ▸ (Rat.HeightOneSpectrum.primesEquiv v).2
  have hq2 : 2 ≤ q := hq_prime.two_le
  have hq1 : 1 < q := hq_prime.one_lt
  set R := v.adicCompletionIntegers ℚ
  set W := E.baseChange (v.adicCompletion ℚ)
  set W' := W.minimal R
  have : Finite (IsLocalRing.ResidueField R) :=
    Nat.finite_of_card_ne_zero (show q ≠ 0 by omega)
  have hpt := card_point_le (W'.reduction R).toAffine
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hM : (1 : ℝ) ≤ (q : ℝ) := by linarith
  have hps : ∀ k : ℕ, |((PowerSeries.coeff k (W.localPowerSeries R) : ℤ) : ℝ)| ≤ ((q : ℝ) ^ 2) ^ k := by
    intro k
    have h2q : 2 * (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    suffices ∃ a b : ℤ, |(a : ℝ)| ≤ (q : ℝ) ∧ |(b : ℝ)| ≤ (q : ℝ) ∧
        W.localPolynomial R = 1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 by
      obtain ⟨a, b, ha, hb, hpoly⟩ := this
      have hbnd := inv_poly_bound hM ha hb k
      rw [← hpoly] at hbnd
      exact hbnd.trans (pow_le_pow_left₀ (by positivity) h2q k)
    dsimp only [WeierstrassCurve.localPolynomial]
    have h0 : |((0 : ℤ) : ℝ)| ≤ (q : ℝ) := by simp only [Int.cast_zero, abs_zero]; positivity
    split_ifs
    · refine ⟨(q : ℤ) + 1 - Nat.card (W'.reduction R).toAffine.Point, (q : ℤ), ?_, ?_, rfl⟩
      · rw [abs_le]
        have hp1 : (1 : ℝ) ≤ Nat.card (W'.reduction R).toAffine.Point := by exact_mod_cast hpt.1
        have hp2 : (Nat.card (W'.reduction R).toAffine.Point : ℝ) ≤ 2 * (q : ℝ) + 1 := by exact_mod_cast hpt.2
        push_cast; constructor <;> linarith
      · rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    · exact ⟨1, 0, by simpa using hM, h0, by simp⟩
    · exact ⟨-1, 0, by simpa using hM, h0, by simp⟩
    · exact ⟨0, 0, h0, h0, by simp⟩
  refine ⟨fun n => ?_, fun n hfn => ?_⟩
  · change |(ofPowerSeries q (W.localPowerSeries R) n : ℝ)| ≤ (n : ℝ) ^ 2
    by_cases hn : ∃ k : ℕ, q ^ k = n
    · obtain ⟨k, rfl⟩ := hn
      rw [ofPowerSeries_apply_pow hq1]; simpa [← pow_mul, mul_comm 2 k] using hps k
    · rw [ofPowerSeries_apply hq1, Function.extend_apply' _ _ _ hn, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  · by_contra hno; apply hfn
    change ofPowerSeries q (W.localPowerSeries R) n = 0
    rw [ofPowerSeries_apply hq1, Function.extend_apply' _ _ _ hno]; rfl

lemma LFunction_bound (E : WeierstrassCurve ℚ) :
    ∀ n : ℕ, |(E.LFunction n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  classical
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun v => Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let loc : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ :=
    fun v => (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
  have hq_inj : Function.Injective q := fun v₁ v₂ h =>
    Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (by simpa [q, card_res] using h))
  have : Northcott q := ⟨fun B => (Set.finite_Iic B).preimage hq_inj.injOn⟩
  have hfin : ∀ s : Finset (HeightOneSpectrum (𝓞 ℚ)),
      (∀ n : ℕ, |((∏ v ∈ s, loc v) n : ℝ)| ≤ (n : ℝ) ^ 2) ∧
      (∀ n : ℕ, (∏ v ∈ s, loc v) n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → ∃ v ∈ s, q v = p) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun n => ?_, fun n hn p hp hpn => ?_⟩
      · rcases eq_or_ne n 1 with rfl | h1
        · simp
        · simp [ArithmeticFunction.one_apply_ne h1]
      · rcases eq_or_ne n 1 with rfl | h1
        · exact absurd (Nat.le_of_dvd one_pos hpn) (by linarith [hp.two_le])
        · simp [ArithmeticFunction.one_apply_ne h1] at hn
    | insert v s hv ih =>
      obtain ⟨hbnds, hsups⟩ := ih
      obtain ⟨hbndv, hpowv⟩ := loc_props E v
      have hq_prime : (q v).Prime := by
        change (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))).Prime
        rw [card_res v]; exact (Rat.HeightOneSpectrum.primesEquiv v).2
      rw [Finset.prod_insert hv]
      have huniq : ∀ {n : ℕ} {x y : ℕ × ℕ},
          x ∈ n.divisorsAntidiagonal → y ∈ n.divisorsAntidiagonal →
          loc v x.1 * (∏ u ∈ s, loc u) x.2 ≠ 0 →
          loc v y.1 * (∏ u ∈ s, loc u) y.2 ≠ 0 → x = y := by
        intro n x y hx hy hxn hyn
        obtain ⟨a, ha⟩ := hpowv x.1 (left_ne_zero_of_mul hxn)
        obtain ⟨b, hb⟩ := hpowv y.1 (left_ne_zero_of_mul hyn)
        have hnd : ∀ z : ℕ, (∏ u ∈ s, loc u) z ≠ 0 → ¬ q v ∣ z := fun z hz hd => by
          obtain ⟨u, hus, huq⟩ := hsups z hz (q v) hq_prime hd; exact hv (hq_inj huq ▸ hus)
        have hnx := hnd x.2 (right_ne_zero_of_mul hxn)
        have hny := hnd y.2 (right_ne_zero_of_mul hyn)
        have heq : q v ^ a * x.2 = q v ^ b * y.2 := by
          rw [ha, hb, (Nat.mem_divisorsAntidiagonal.mp hx).1, (Nat.mem_divisorsAntidiagonal.mp hy).1]
        have hab : a = b := by
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exfalso; apply hnx
            have h1 : q v ^ a * x.2 = q v ^ a * (q v ^ (b - a) * y.2) := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le, heq]
            have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos hq_prime.pos a) h1
            exact h2 ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
          · rfl
          · exfalso; apply hny
            have h1 : q v ^ b * y.2 = q v ^ b * (q v ^ (a - b) * x.2) := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hgt.le, heq.symm]
            have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos hq_prime.pos b) h1
            exact h2 ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
        have h1 : x.1 = y.1 := by rw [← ha, ← hb, hab]
        exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left (pow_pos hq_prime.pos a) (hab ▸ heq))
      refine ⟨fun n => ?_, fun n hn p hp hpn => ?_⟩
      · rw [ArithmeticFunction.mul_apply]
        by_cases hex : ∃ x ∈ n.divisorsAntidiagonal, loc v x.1 * (∏ u ∈ s, loc u) x.2 ≠ 0
        · obtain ⟨x, hx, hxn⟩ := hex
          rw [Finset.sum_eq_single x (fun y hy hne => by_contra fun hyn => hne (huniq hy hx hyn hxn))
            (fun hno => absurd hx hno), Int.cast_mul, abs_mul]
          calc |(loc v x.1 : ℝ)| * |((∏ u ∈ s, loc u) x.2 : ℝ)|
              ≤ (x.1 : ℝ) ^ 2 * (x.2 : ℝ) ^ 2 := mul_le_mul (hbndv x.1) (hbnds x.2) (abs_nonneg _) (by positivity)
            _ = (n : ℝ) ^ 2 := by rw [← mul_pow, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hx).1]
        · push Not at hex; rw [Finset.sum_eq_zero hex, Int.cast_zero, abs_zero]; positivity
      · rw [ArithmeticFunction.mul_apply] at hn
        obtain ⟨x, hx, hxn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
        rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1] at hpn
        rcases hp.dvd_mul.mp hpn with h1 | h2
        · obtain ⟨k, hk⟩ := hpowv x.1 (left_ne_zero_of_mul hxn)
          exact ⟨v, Finset.mem_insert_self v s,
            ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow (hk.symm ▸ h1))).symm⟩
        · obtain ⟨u, hus, huq⟩ := hsups x.2 (right_ne_zero_of_mul hxn) p hp h2
          exact ⟨u, Finset.mem_insert_of_mem hus, huq⟩
  intro n
  obtain ⟨s, hs⟩ := (tendsTo_eulerProduct_ofPowerSeries q
    (fun v => (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ))
    (fun _ => constantCoeff_invOfUnit _ 1) n).exists
  have hs' : (∏ v ∈ s, loc v) n = E.LFunction n := hs
  rw [← hs']; exact (hfin s).1 n

theorem lseries_summable_four (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) 4 :=
  LSeriesSummable_of_le_const_mul_rpow (x := 3) (s := 4) (by norm_num) ⟨1, fun n _ => by
    rw [Complex.norm_intCast, show (3 : ℝ) - 1 = 2 by norm_num, one_mul, Real.rpow_ofNat]
    exact LFunction_bound E n⟩

end OMA_L4

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R3.H1 :=
by
  intro A B hAB
  let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  have hΔ : E.Δ ≠ 0 := by
    have hq : (4 * A ^ 3 + 27 * B ^ 2 : ℚ) ≠ 0 := by exact_mod_cast hAB
    have hEq : E.Δ = -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    rw [hEq]
    exact mul_ne_zero (by norm_num) hq
  haveI : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  exact OMA_L4.lseries_summable_four E
