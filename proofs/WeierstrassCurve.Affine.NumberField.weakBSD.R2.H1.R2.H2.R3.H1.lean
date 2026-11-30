import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R3
import Mathlib

/-!
Crude-bound continuity and Mellin transform of the number-field elliptic curve theta function
at `Re s = d + 6`.
-/

namespace OMA_CrudeMellin

open NumberField IsDedekindDomain ArithmeticFunction

lemma residueField_card_eq_absNorm {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal := by
  have hvalK : ∀ k : K, Valued.v (algebraMap K (v.adicCompletion K) k) = v.valuation K k :=
    fun k ↦ v.valuedAdicCompletion_eq_valuation' k
  let f : 𝓞 K →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (IsLocalRing.residue _).comp (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
  have hker : RingHom.ker f = v.asIdeal := by
    ext r
    simp only [RingHom.mem_ker, f, RingHom.coe_comp, Function.comp_apply,
      IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hval : Valued.v (((algebraMap (𝓞 K) (v.adicCompletionIntegers K) r) :
        v.adicCompletion K)) = v.intValuation r := by
      rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
      change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K r)) = _
      rw [hvalK, HeightOneSpectrum.valuation_of_algebraMap]
    rw [hval, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact ⟨fun h ↦ lt_of_le_of_ne (v.intValuation_le_one r) h, ne_of_lt⟩
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have hopen : IsOpen {u : v.adicCompletion K | Valued.v (u - x.1) < 1} := by
      rw [isOpen_iff_mem_nhds]
      intro a ha
      rw [Valued.mem_nhds]
      refine ⟨1, fun b hb ↦ ?_⟩
      change Valued.v (b - x.1) < 1
      have hba : Valued.v (b - a) < 1 := by simpa [Valuation.restrict_lt_iff] using hb
      have hsplit : b - x.1 = (b - a) + (a - x.1) := by ring
      rw [hsplit]
      exact lt_of_le_of_lt (map_add_le_max Valued.v _ _) (max_lt hba ha)
    obtain ⟨z, hzx⟩ :=
      (HeightOneSpectrum.denseRange_algebraMap K v).exists_mem_open hopen ⟨x.1, by simp⟩
    have hzx : Valued.v (algebraMap K (v.adicCompletion K) z - x.1) < 1 := hzx
    have hz_le : v.valuation K z ≤ 1 := by
      rw [← hvalK]
      have h1 : algebraMap K (v.adicCompletion K) z =
          (algebraMap K (v.adicCompletion K) z - x.1) + x.1 := by ring
      rw [h1]
      exact le_trans (map_add_le_max Valued.v _ _) (max_le hzx.le x.2)
    have hz_mem : z ∈ v.valuationSubringAtPrime K := by
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
      exact hz_le
    obtain ⟨a, b, hb, hzab⟩ := hz_mem
    have hb_not : b ∉ v.asIdeal := hb
    have : v.asIdeal.IsMaximal := v.isMaximal
    let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have hb_ne : Ideal.Quotient.mk v.asIdeal b ≠ 0 := by
      rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk v.asIdeal b)⁻¹
    have hbb' : b * b' - 1 ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hb',
        mul_inv_cancel₀ hb_ne, sub_self]
    refine ⟨a * b', ?_⟩
    change IsLocalRing.residue _ (algebraMap (𝓞 K) (v.adicCompletionIntegers K) (a * b')) =
      IsLocalRing.residue _ x
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    apply ne_of_lt
    change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * b')) - x.1) < 1
    have hsplit : algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * b')) - x.1 =
        algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * b') - z) +
          (algebraMap K (v.adicCompletion K) z - x.1) := by
      rw [map_sub]; ring
    rw [hsplit]
    refine lt_of_le_of_lt (map_add_le_max Valued.v _ _) (max_lt ?_ hzx)
    rw [hvalK]
    have hb0 : algebraMap (𝓞 K) K b ≠ 0 := fun h ↦ hb_not <| by
      have : b = 0 := FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h)
      rw [this]; exact v.asIdeal.zero_mem
    have hsub : algebraMap (𝓞 K) K (a * b') - z =
        algebraMap (𝓞 K) K (a * (b * b' - 1)) / algebraMap (𝓞 K) K b := by
      have hz' : z = algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b := by
        simpa [div_eq_mul_inv] using hzab
      rw [hz', map_mul, map_mul, map_sub, map_mul, map_one]; field_simp [hb0]
    rw [hsub, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_one_iff.mpr hb_not,
      div_one, HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact v.asIdeal.mul_mem_left a hbb'
  rw [← Nat.card_congr (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv, hker,
    Ideal.absNorm_apply, Submodule.cardQuot_apply]

lemma northcott_absNorm (K : Type*) [Field K] [NumberField K] :
    Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal) :=
  ⟨fun B ↦ Set.Finite.of_finite_image
    ((Ideal.finite_setOfPred_absNorm_le B).subset fun _ ⟨_, hv, hI⟩ ↦ hI ▸ hv)
    fun _ _ _ _ h ↦ HeightOneSpectrum.ext h⟩

lemma card_heightOneSpectrum_absNorm_eq_le (K : Type*) [Field K] [NumberField K]
    (m : ℕ) (hm : 1 < m) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v ∈ T, Ideal.absNorm v.asIdeal = m) :
    T.card ≤ Module.finrank ℤ (𝓞 K) := by
  have hdvd : ∀ v ∈ T, v.asIdeal ∣ Ideal.span {(m : 𝓞 K)} := by
    intro v hv
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
      map_natCast, ← hT v hv]
    have : Finite (𝓞 K ⧸ v.asIdeal) :=
      (Ideal.absNorm_ne_zero_iff v.asIdeal).mp (by rw [hT v hv]; omega)
    let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
    have hcard : Fintype.card (𝓞 K ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
      rw [← Nat.card_eq_fintype_card, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [← hcard, ← nsmul_one]
    exact card_nsmul_eq_zero
  have hprod : (∏ v ∈ T, v.asIdeal) ∣ Ideal.span {(m : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun u _ v _ huv ↦ Ideal.isCoprime_iff_sup_eq.mpr
      (u.isMaximal.coprime_of_ne v.isMaximal fun h ↦ huv (HeightOneSpectrum.ext h)))
      hdvd
  have hnorm_dvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hprod)
  rw [map_prod, Finset.prod_congr rfl fun v hv ↦ hT v hv, Finset.prod_const,
    Ideal.absNorm_span_natCast] at hnorm_dvd
  exact (Nat.pow_le_pow_iff_right hm).mp (Nat.le_of_dvd (pow_pos (by omega) _) hnorm_dvd)

lemma card_point_le_sq_add_one {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve.Affine F) :
    Nat.card W.Point ≤ Nat.card F ^ 2 + 1 := by
  let f : W.Point → Option (F × F) := fun P ↦ match P with
    | .zero => none
    | .some x y _ => some (x, y)
  have hf : Function.Injective f := fun P Q h ↦ by
    cases P <;> cases Q <;> simp [f] at h ⊢; exact h
  calc Nat.card W.Point
      ≤ Nat.card (Option (F × F)) := Nat.card_le_card_of_injective f hf
    _ = Nat.card F ^ 2 + 1 := by simp [Nat.card_prod, sq]

lemma invOfUnit_quadratic_coeff_bound (a b : ℤ) (M : ℕ) (hM : 1 ≤ M)
    (ha : |a| ≤ M) (hb : |b| ≤ M) :
    let P : Polynomial ℤ := 1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2
    let g : PowerSeries ℤ := PowerSeries.invOfUnit (P : PowerSeries ℤ) 1
    g.constantCoeff = 1 ∧ ∀ k, |g.coeff k| ≤ ((2 * M : ℕ) : ℤ) ^ k := by
  intro P g
  have hP0 : PowerSeries.constantCoeff (P : PowerSeries ℤ) = 1 := by simp [P]
  have hmul : (P : PowerSeries ℤ) * g = 1 := PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) 1 hP0
  have hPcoeff : ∀ j, (P : PowerSeries ℤ).coeff j =
      if j = 0 then 1 else if j = 1 then -a else if j = 2 then b else 0 := by
    intro j
    rw [Polynomial.coeff_coe]
    rcases j with _ | _ | _ | j <;>
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow] <;> simp
  have hg0 : g.coeff 0 = 1 := by
    have h := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, hP0, one_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff] at h
    exact h
  have hg1 : g.coeff 1 = a := by
    have h := congrArg (PowerSeries.coeff 1) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, hPcoeff 0, hPcoeff 1, hg0] at h
    simp only [PowerSeries.coeff_one, one_ne_zero, ↓reduceIte] at h
    linarith
  have hg_rec : ∀ k, g.coeff (k + 2) = a * g.coeff (k + 1) - b * g.coeff k := by
    intro k
    have h := congrArg (PowerSeries.coeff (k + 2)) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ] at h
    have hrest : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        (P : PowerSeries ℤ).coeff (p.1 + 2) * g.coeff p.2 = b * g.coeff k := by
      rw [Finset.sum_eq_single (0, k)]
      · rw [hPcoeff 2]; simp
      · intro p hp hne
        have hp1 : p.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega))
        rw [hPcoeff (p.1 + 2)]; simp [hp1]
      · intro h; exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k))).elim
    simp only [hPcoeff 0, hPcoeff 1, one_ne_zero, ↓reduceIte, one_mul, PowerSeries.coeff_one,
      Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false] at h
    have hrest' : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        (P : PowerSeries ℤ).coeff (p.1 + 1 + 1) * g.coeff p.2 = b * g.coeff k := hrest
    rw [hrest'] at h
    linarith
  refine ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact hg0, fun k ↦ ?_⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · simp [hg0]
    · rw [hg1, pow_one]; push_cast; linarith
    · rw [hg_rec]
      have h1 := ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      have h2M1 : (1 : ℤ) ≤ (2 * M : ℕ) := by omega
      have hpow : ((2 * M : ℕ) : ℤ) ^ k ≤ ((2 * M : ℕ) : ℤ) ^ (k + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (by omega : (0 : ℤ) ≤ (2 * M : ℕ)) k]
      calc |a * g.coeff (k + 1) - b * g.coeff k|
          ≤ |a| * |g.coeff (k + 1)| + |b| * |g.coeff k| := by
            rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
        _ ≤ (M : ℤ) * ((2 * M : ℕ) : ℤ) ^ (k + 1) + (M : ℤ) * ((2 * M : ℕ) : ℤ) ^ (k + 1) :=
            add_le_add (mul_le_mul ha h1 (abs_nonneg _) (by positivity))
              ((mul_le_mul hb h2 (abs_nonneg _) (by positivity)).trans
                (mul_le_mul_of_nonneg_left hpow (by positivity)))
        _ = ((2 * M : ℕ) : ℤ) ^ (k + 2) := by rw [pow_succ]; push_cast; ring

lemma localPowerSeries_bound {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) :
    let ps := (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
    let q := Ideal.absNorm v.asIdeal
    ps.constantCoeff = 1 ∧ ∀ k, |(ps.coeff k : ℝ)| ≤ (q : ℝ) ^ (3 * k) := by
  intro ps q
  have hq_card : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = q :=
    residueField_card_eq_absNorm v
  have hq : 2 ≤ q := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Nat.finite_of_card_ne_zero (by omega)
  suffices h : ∃ a b : ℤ, |a| ≤ (q ^ 2 : ℕ) ∧ |b| ≤ (q ^ 2 : ℕ) ∧
      (E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) =
        1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 by
    obtain ⟨a, b, ha, hb, hpoly⟩ := h
    have hbound := invOfUnit_quadratic_coeff_bound a b (q ^ 2) (by nlinarith) ha hb
    dsimp only [ps, WeierstrassCurve.localPowerSeries]
    rw [hpoly]
    refine ⟨hbound.1, fun k ↦ ?_⟩
    have hkR : |((PowerSeries.invOfUnit ((1 - Polynomial.C a * Polynomial.X +
        Polynomial.C b * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) 1).coeff k : ℝ)| ≤
        ((2 * q ^ 2 : ℕ) : ℝ) ^ k := by exact_mod_cast hbound.2 k
    have h2q : ((2 * q ^ 2 : ℕ) : ℝ) ≤ (q : ℝ) ^ 3 := by
      exact_mod_cast (by nlinarith : 2 * q ^ 2 ≤ q ^ 3)
    calc _ ≤ ((2 * q ^ 2 : ℕ) : ℝ) ^ k := hkR
      _ ≤ ((q : ℝ) ^ 3) ^ k := pow_le_pow_left₀ (by positivity) h2q k
      _ = (q : ℝ) ^ (3 * k) := by rw [← pow_mul]
  dsimp only [WeierstrassCurve.localPolynomial]
  split_ifs
  · refine ⟨(q : ℤ) + 1 - Nat.card (((E.baseChange (v.adicCompletion K)).minimal
      (v.adicCompletionIntegers K)).reduction (v.adicCompletionIntegers K)).toAffine.Point,
      (q : ℤ), ?_, ?_, by simp [hq_card]⟩
    · have hpt := card_point_le_sq_add_one
        (((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).reduction
          (v.adicCompletionIntegers K)).toAffine
      rw [hq_card] at hpt
      rw [abs_le]; push_cast; constructor <;> nlinarith
    · rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith
  · exact ⟨1, 0, by simp; omega, by simp, by simp⟩
  · exact ⟨-1, 0, by simp; omega, by simp, by simp [sub_neg_eq_add]⟩
  · exact ⟨0, 0, by simp, by simp, by simp⟩

lemma finset_sum_mul_le {f g : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (N : ℕ) (σ : ℝ) :
    ∑ n ∈ Finset.Icc 1 N, (f * g) n / (n : ℝ) ^ σ ≤
      (∑ a ∈ Finset.Icc 1 N, f a / (a : ℝ) ^ σ) *
        (∑ b ∈ Finset.Icc 1 N, g b / (b : ℝ) ^ σ) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hstep : ∀ n ∈ Finset.Icc 1 N,
      (f * g) n / (n : ℝ) ^ σ =
        ∑ p ∈ n.divisorsAntidiagonal, (f p.1 / (p.1 : ℝ) ^ σ) * (g p.2 / (p.2 : ℝ) ^ σ) := by
    intro n _
    rw [ArithmeticFunction.mul_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    rw [← hprod, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      mul_div_mul_comm]
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦
      mul_nonneg (div_nonneg (hf _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (div_nonneg (hg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨n, hn, hpn⟩ := hp
    obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hpn
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hp1 : 0 < p.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hprod; exact hn0 hprod.symm
    have hp2 : 0 < p.2 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hprod; exact hn0 hprod.symm
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, by nlinarith⟩,
      Finset.mem_Icc.mpr ⟨hp2, by nlinarith⟩⟩
  · intro m _ n _ hmn
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hpm hpn
    exact hmn ((Nat.mem_divisorsAntidiagonal.mp hpm).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hpn).1)

lemma finset_prod_abs_le {ι : Type*} (S : Finset ι) (f : ι → ArithmeticFunction ℤ)
    (M : ι → ArithmeticFunction ℝ) (hM : ∀ i n, |(f i n : ℝ)| ≤ M i n) :
    ∀ n, |(((∏ i ∈ S, f i) n : ℤ) : ℝ)| ≤ (∏ i ∈ S, M i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => intro n; rcases n with _ | _ | n <;> simp
  | @insert a S ha ih =>
    intro n
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ArithmeticFunction.mul_apply,
      ArithmeticFunction.mul_apply, Int.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (hM a p.1) (ih p.2) (abs_nonneg _) (le_trans (abs_nonneg _) (hM a p.1))

lemma finset_sum_prod_le {ι : Type*} (S : Finset ι) (M : ι → ArithmeticFunction ℝ)
    (hM : ∀ i n, 0 ≤ M i n) (N : ℕ) (σ : ℝ) :
    ∑ n ∈ Finset.Icc 1 N, (∏ i ∈ S, M i) n / (n : ℝ) ^ σ ≤
      ∏ i ∈ S, ∑ n ∈ Finset.Icc 1 N, M i n / (n : ℝ) ^ σ := by
  classical
  have hprod_nonneg : ∀ (T : Finset ι) n, 0 ≤ (∏ i ∈ T, M i) n := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro n; rcases n with _ | _ | n <;> simp
    | @insert a T ha ih =>
      intro n
      rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply]
      exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hM a p.1) (ih p.2)
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    by_cases hN : 1 ≤ N
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro b _ hb; simp [ArithmeticFunction.one_apply_ne hb]
      · intro h; exact (h (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)).elim
    · have : N = 0 := by omega
      subst this; simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine (finset_sum_mul_le (hM a) (hprod_nonneg S) N σ).trans ?_
    exact mul_le_mul_of_nonneg_left ih
      (Finset.sum_nonneg fun n _ ↦ div_nonneg (hM a n) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

lemma lseries_summable_six
    (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 6 := by
  classical
  let q : HeightOneSpectrum (𝓞 K) → ℕ := fun v ↦ Ideal.absNorm v.asIdeal
  let ps : HeightOneSpectrum (𝓞 K) → PowerSeries ℤ := fun v ↦
    (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let ef : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v ↦
    ofPowerSeries (q v) (ps v)
  have hL_eq : E.LFunction = eulerProduct ef := by
    dsimp only [WeierstrassCurve.LFunction, WeierstrassCurve.localEulerFactor, ef, q, ps]
    congr 1; ext v; rw [residueField_card_eq_absNorm v]
  have : Northcott q := northcott_absNorm K
  have hps0 : ∀ v, (ps v).constantCoeff = 1 := fun v ↦ (localPowerSeries_bound E v).1
  have hconv := tendsTo_eulerProduct_ofPowerSeries q ps hps0
  let M : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℝ := fun v ↦
    ofPowerSeries (q v) (PowerSeries.mk fun k ↦ (q v : ℝ) ^ (3 * k))
  have hM_nonneg : ∀ v n, 0 ≤ M v n := by
    intro v n
    have hqv : 1 < q v := NumberField.HeightOneSpectrum.one_lt_absNorm v
    rw [ofPowerSeries_apply hqv]
    by_cases hn : ∃ k, (q v) ^ k = n
    · obtain ⟨k, rfl⟩ := hn
      rw [(Nat.pow_right_injective hqv).extend_apply, PowerSeries.coeff_mk]; positivity
    · rw [Function.extend_apply' _ _ _ hn]; simp
  have hM_bound : ∀ v n, |(ef v n : ℝ)| ≤ M v n := by
    intro v n
    have hqv : 1 < q v := NumberField.HeightOneSpectrum.one_lt_absNorm v
    dsimp only [ef, M]
    rw [ofPowerSeries_apply hqv, ofPowerSeries_apply hqv]
    by_cases hn : ∃ k, (q v) ^ k = n
    · obtain ⟨k, rfl⟩ := hn
      rw [(Nat.pow_right_injective hqv).extend_apply, (Nat.pow_right_injective hqv).extend_apply,
        PowerSeries.coeff_mk]
      exact (localPowerSeries_bound E v).2 k
    · rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn]; simp
  have hfactor : ∀ (v : HeightOneSpectrum (𝓞 K)) (N : ℕ),
      ∑ n ∈ Finset.Icc 1 N, M v n / (n : ℝ) ^ (6 : ℝ) ≤
        Real.exp (2 * ((q v : ℝ) ^ (3 : ℝ))⁻¹) := by
    intro v N
    have hqv : 1 < q v := NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hq2 : (2 : ℝ) ≤ (q v : ℝ) := by exact_mod_cast hqv
    let r : ℝ := ((q v : ℝ) ^ (3 : ℝ))⁻¹
    have hr0 : 0 ≤ r := by positivity
    have hr_le : r ≤ 1 / 2 := by
      dsimp only [r]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      have h8 : (8 : ℝ) ≤ (q v : ℝ) ^ (3 : ℝ) := by
        simpa [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num] using
          Real.rpow_le_rpow (by norm_num) hq2 (by norm_num : (0 : ℝ) ≤ 3)
      have h2 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
      linarith
    have hsum_le : ∑ n ∈ Finset.Icc 1 N, M v n / (n : ℝ) ^ (6 : ℝ) ≤
        ∑ k ∈ Finset.range (N + 1), r ^ k := by
      calc ∑ n ∈ Finset.Icc 1 N, M v n / (n : ℝ) ^ (6 : ℝ)
          = ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ∃ k, (q v) ^ k = n),
              M v n / (n : ℝ) ^ (6 : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            split_ifs with hn
            · rfl
            · dsimp only [M]; rw [ofPowerSeries_apply hqv, Function.extend_apply' _ _ _ hn]; simp
        _ ≤ ∑ n ∈ (Finset.range (N + 1)).image (fun k ↦ (q v) ^ k),
              M v n / (n : ℝ) ^ (6 : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ ↦
              div_nonneg (hM_nonneg v n) (by positivity)
            intro n hn
            rw [Finset.mem_filter, Finset.mem_Icc] at hn
            obtain ⟨⟨_, hnN⟩, k, rfl⟩ := hn
            exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by
              have := Nat.lt_pow_self hqv (n := k); omega), rfl⟩
        _ = ∑ k ∈ Finset.range (N + 1), M v ((q v) ^ k) / (((q v) ^ k : ℕ) : ℝ) ^ (6 : ℝ) :=
            Finset.sum_image fun _ _ _ _ h ↦ Nat.pow_right_injective hqv h
        _ = ∑ k ∈ Finset.range (N + 1), r ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [M, r]
            rw [ofPowerSeries_apply_pow hqv, PowerSeries.coeff_mk, Nat.cast_pow,
              show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
            have hq0 : (q v : ℝ) ≠ 0 := by positivity
            rw [div_eq_mul_inv, ← pow_mul, ← pow_mul, show k * 6 = 3 * k + 3 * k by omega,
              pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq0), one_mul]
    have hgeom : ∑ k ∈ Finset.range (N + 1), r ^ k ≤ (1 - r)⁻¹ := by
      have hpos : 0 < 1 - r := by linarith
      rw [inv_eq_one_div, le_div_iff₀ hpos, geom_sum_mul_neg]
      linarith [pow_nonneg hr0 (N + 1)]
    have hinv_le : (1 - r)⁻¹ ≤ 1 + 2 * r := by
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - r)]
      nlinarith
    exact hsum_le.trans (hgeom.trans (hinv_le.trans (by
      linarith [Real.add_one_le_exp (2 * r)])))
  have hpsum : Summable (fun m : ℕ ↦ ((m : ℝ) ^ (3 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  let d : ℕ := Module.finrank ℤ (𝓞 K)
  let C : ℝ := Real.exp (2 * (d : ℝ) * ∑' m : ℕ, ((m : ℝ) ^ (3 : ℝ))⁻¹)
  have hS_sum : ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      ∑ v ∈ S, ((q v : ℝ) ^ (3 : ℝ))⁻¹ ≤ (d : ℝ) * ∑' m : ℕ, ((m : ℝ) ^ (3 : ℝ))⁻¹ := by
    intro S
    have hgrp : ∑ v ∈ S, ((q v : ℝ) ^ (3 : ℝ))⁻¹ =
        ∑ m ∈ S.image q, ((S.filter (fun v ↦ q v = m)).card : ℝ) * ((m : ℝ) ^ (3 : ℝ))⁻¹ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := q) (t := S.image q)
        (fun v hv ↦ Finset.mem_image_of_mem q hv)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_congr rfl (fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hgrp]
    calc ∑ m ∈ S.image q, ((S.filter (fun v ↦ q v = m)).card : ℝ) * ((m : ℝ) ^ (3 : ℝ))⁻¹
        ≤ ∑ m ∈ S.image q, (d : ℝ) * ((m : ℝ) ^ (3 : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
          obtain ⟨v0, _, rfl⟩ := Finset.mem_image.mp hm
          exact_mod_cast card_heightOneSpectrum_absNorm_eq_le K (q v0)
            (NumberField.HeightOneSpectrum.one_lt_absNorm v0)
            (S.filter (fun v ↦ q v = q v0)) (fun v hv ↦ (Finset.mem_filter.mp hv).2)
      _ = (d : ℝ) * ∑ m ∈ S.image q, ((m : ℝ) ^ (3 : ℝ))⁻¹ := by rw [Finset.mul_sum]
      _ ≤ (d : ℝ) * ∑' m : ℕ, ((m : ℝ) ^ (3 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (hpsum.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity)
  rw [LSeriesSummable]
  refine Summable.of_norm_bounded (g := fun n ↦ ‖LSeries.term (fun k ↦ (E.LFunction k : ℂ)) 6 n‖) ?_
    fun _ ↦ le_rfl
  refine summable_of_sum_le (c := C) (fun _ ↦ norm_nonneg _) fun F ↦ ?_
  let N := F.sup id
  have hN_ev : ∀ᶠ S in Filter.atTop, ∀ n ∈ Finset.Icc 1 N, (∏ v ∈ S, ef v) n = E.LFunction n := by
    rw [hL_eq]
    exact (Filter.eventually_all_finset (Finset.Icc 1 N)).mpr fun n _ ↦ hconv n
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp hN_ev
  have hS' := hS S le_rfl
  calc ∑ n ∈ F, ‖LSeries.term (fun k ↦ (E.LFunction k : ℂ)) 6 n‖
      = ∑ n ∈ F.filter (· ≠ 0), |(E.LFunction n : ℝ)| / (n : ℝ) ^ (6 : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        split_ifs with hn
        · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_intCast,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.re_ofNat]
        · push Not at hn; simp [hn]
    _ ≤ ∑ n ∈ Finset.Icc 1 N, |(E.LFunction n : ℝ)| / (n : ℝ) ^ (6 : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
        intro n hn
        rw [Finset.mem_filter] at hn
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn.2, Finset.le_sup (f := id) hn.1⟩
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (∏ v ∈ S, M v) n / (n : ℝ) ^ (6 : ℝ) := by
        refine Finset.sum_le_sum fun n hn ↦ div_le_div_of_nonneg_right ?_ (by positivity)
        rw [← hS' n hn]
        exact finset_prod_abs_le S ef M hM_bound n
    _ ≤ ∏ v ∈ S, ∑ n ∈ Finset.Icc 1 N, M v n / (n : ℝ) ^ (6 : ℝ) :=
        finset_sum_prod_le S M hM_nonneg N 6
    _ ≤ ∏ v ∈ S, Real.exp (2 * ((q v : ℝ) ^ (3 : ℝ))⁻¹) :=
        Finset.prod_le_prod (fun v _ ↦ Finset.sum_nonneg fun n _ ↦
          div_nonneg (hM_nonneg v n) (by positivity)) fun v _ ↦ hfactor v N
    _ = Real.exp (∑ v ∈ S, 2 * ((q v : ℝ) ^ (3 : ℝ))⁻¹) := (Real.exp_sum _ _).symm
    _ ≤ C := by
        dsimp only [C]
        rw [← Finset.mul_sum, mul_assoc]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hS_sum S) (by norm_num))


section MellinSection

open MeasureTheory Set Filter
open ENNReal (ofReal ofReal_mul ofReal_ne_top ofReal_lt_top ofReal_one ofReal_le_ofReal
  measurable_ofReal measurable_toReal toReal_mono toReal_ofReal ofReal_eq_ofReal_iff
  ofReal_tsum_of_nonneg)
open Real (norm_of_nonneg range_exp hasDerivAt_exp exp_injective exp exp_pos exp_add exp_mul Gamma Gamma_pos_of_pos rpow_nonneg rpow_neg mul_rpow
  rpow_add rpow_one rpow_zero zero_rpow)
open Complex (exp_ne_zero real_smul ofRealCLM ofRealCLM_apply Gamma_eq_integral GammaIntegral_eq_mellin ofReal_exp ofReal_natCast cpow_neg cpow_def_of_ne_zero log_exp
  norm_real norm_cpow_eq_rpow_re_of_pos sub_re one_re ofReal_re continuous_ofReal)
open scoped Topology ENNReal

section KernelW

noncomputable def WKer (m : ℕ) (t : ℝ) (u : Fin m → ℝ) : ℝ :=
  exp (-(t * exp (-(∑ i, u i)) + ∑ i, exp (u i)))

noncomputable def WFun (m : ℕ) (t : ℝ) : ℝ := ∫ u : Fin m → ℝ, WKer m t u

noncomputable def WEnn (m : ℕ) (t : ℝ) : ℝ≥0∞ := ∫⁻ u : Fin m → ℝ, ofReal (WKer m t u)

lemma WKer_cont (m : ℕ) : Continuous (fun p : ℝ × (Fin m → ℝ) ↦ WKer m p.1 p.2) := by
  unfold WKer; fun_prop

lemma WEnn_meas (m : ℕ) : Measurable (WEnn m) :=
  (measurable_ofReal.comp (WKer_cont m).measurable).lintegral_prod_right'

lemma exp_neg_exp_meas : Measurable (fun v : ℝ ↦ exp (-exp v)) := by fun_prop

lemma WEnn_prod_meas (m : ℕ) : Measurable (fun p : ℝ × ℝ ↦ WEnn m (p.1 * exp (-p.2))) :=
  (WEnn_meas m).comp (by fun_prop)

lemma WEnn_anti (m : ℕ) : Antitone (WEnn m) := fun _ _ hle ↦
  lintegral_mono fun _ ↦ ofReal_le_ofReal <| by unfold WKer; gcongr

lemma WEnn_zero (t : ℝ) : WEnn 0 t = ofReal (exp (-t)) := by
  unfold WEnn WKer
  change ∫⁻ u : Fin 0 → ℝ, _ ∂Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) = _
  rw [Measure.pi_of_empty _ (0 : Fin 0 → ℝ), lintegral_dirac]; simp

lemma WFun_zero (t : ℝ) : WFun 0 t = exp (-t) := by
  unfold WFun WKer
  change ∫ u : Fin 0 → ℝ, _ ∂Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) = _
  rw [Measure.pi_of_empty _ (0 : Fin 0 → ℝ), integral_dirac]; simp

abbrev pi0 (m : ℕ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0

lemma WKer_succ_symm (m : ℕ) (t v : ℝ) (w : Fin m → ℝ) :
    WKer (m + 1) t ((pi0 m).symm (v, w)) =
      exp (-exp v) * WKer m (t * exp (-v)) w := by
  unfold WKer
  have h1 : ∑ i : Fin (m + 1),
      (pi0 m).symm (v, w) i =
      v + ∑ j : Fin m, w j := by
    rw [Fin.sum_univ_succ]; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  have h2 : ∑ i : Fin (m + 1),
      exp ((pi0 m).symm (v, w) i) =
      exp v + ∑ j : Fin m, exp (w j) := by
    rw [Fin.sum_univ_succ]; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [h1, h2, ← exp_add]; congr 1; rw [neg_add v, exp_add]; ring

lemma WEnn_succ (m : ℕ) (t : ℝ) :
    WEnn (m + 1) t = ∫⁻ v : ℝ, ofReal (exp (-exp v)) * WEnn m (t * exp (-v)) := by
  unfold WEnn
  let e := pi0 m
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  rw [← he.lintegral_comp_emb e.symm.measurableEmbedding]
  have hm : Measurable fun p : ℝ × (Fin m → ℝ) ↦ ofReal (WKer (m + 1) t (e.symm p)) :=
    measurable_ofReal.comp ((WKer_cont (m + 1)).measurable.comp
      (measurable_const.prodMk e.symm.measurable))
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun v ↦ ?_
  dsimp only [e]; simp_rw [WKer_succ_symm, ofReal_mul (exp_pos _).le]
  rw [lintegral_const_mul' _ _ ofReal_ne_top]

lemma lintegral_comp_exp_Ioi (g : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioi 0, g y = ∫⁻ v : ℝ, ofReal (exp v) * g (exp v) := by
  rw [← range_exp, ← Set.image_univ, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g,
    Measure.restrict_univ]
  exact lintegral_congr fun v ↦ by rw [abs_of_pos (exp_pos v)]

lemma lintegral_mellin_scale {a σ : ℝ} (ha : 0 < a) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi 0, ofReal (t ^ (σ - 1)) * g (a * t) =
      ofReal (a ^ (-σ)) * ∫⁻ y in Ioi 0, ofReal (y ^ (σ - 1)) * g y := by
  have him : (fun t : ℝ ↦ a * t) '' Ioi 0 = Ioi 0 := by
    ext y; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨_, ht, h⟩ ↦ h ▸ mul_pos ha ht, fun hy ↦ ⟨y / a, div_pos hy ha, mul_div_cancel₀ y ha.ne'⟩⟩
  have hsc : ∫⁻ y in Ioi 0, ofReal (y ^ (σ - 1)) * g y =
      ofReal (a ^ σ) * ∫⁻ t in Ioi 0, ofReal (t ^ (σ - 1)) * g (a * t) := by
    conv_lhs => rw [← him]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
      (fun x _ ↦ ((hasDerivAt_id' x).const_mul a).hasDerivWithinAt.congr_deriv (mul_one a))
      (fun _ _ _ _ h ↦ mul_left_cancel₀ ha.ne' h), ← lintegral_const_mul' _ _ ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) fun t ht ↦ ?_
    have hp : a * a ^ (σ - 1) = a ^ σ := by
      calc a * a ^ (σ - 1) = a ^ (1 : ℝ) * a ^ (σ - 1) := by rw [rpow_one]
        _ = a ^ (1 + (σ - 1)) := (rpow_add ha _ _).symm
        _ = a ^ σ := by rw [add_sub_cancel]
    rw [abs_of_pos ha, mul_rpow ha.le ht.le, ofReal_mul (rpow_nonneg ha.le _),
      ← mul_assoc, ← mul_assoc, ← ofReal_mul ha.le, hp, mul_assoc]
  have hinv : ofReal (a ^ (-σ)) * ofReal (a ^ σ) = 1 := by
    rw [← ofReal_mul (rpow_nonneg ha.le _), ← rpow_add ha, neg_add_cancel, rpow_zero, ofReal_one]
  rw [hsc, ← mul_assoc, hinv, one_mul]

lemma lintegral_exp_neg_mul_rpow (σ : ℝ) (hσ : 0 < σ) :
    ∫⁻ t in Ioi 0, ofReal (t ^ (σ - 1) * exp (-t)) = ofReal (Gamma σ) := by
  rw [Real.Gamma_eq_integral hσ]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1) * exp (-t)) (Ioi 0) :=
    (Real.GammaIntegral_convergent hσ).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · exact congrArg ofReal (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le

lemma WEnn_lintegral_mellin (m : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    ∫⁻ t in Ioi 0, ofReal (t ^ (σ - 1)) * WEnn m t = ofReal (Gamma σ ^ (m + 1)) := by
  induction m with
  | zero =>
    simp only [zero_add, pow_one, WEnn_zero, ← lintegral_exp_neg_mul_rpow σ hσ]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (ofReal_mul (rpow_nonneg ht.le _)).symm
  | succ m ih =>
    simp_rw [WEnn_succ, ← lintegral_const_mul' _ _ ofReal_ne_top]
    have hm : Measurable fun p : ℝ × ℝ ↦ ofReal (p.1 ^ (σ - 1)) *
        (ofReal (exp (-exp p.2)) * WEnn m (p.1 * exp (-p.2))) :=
      (measurable_ofReal.comp (measurable_fst.pow_const _)).mul
        ((measurable_ofReal.comp (exp_neg_exp_meas.comp measurable_snd)).mul (WEnn_prod_meas m))
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have hinner : ∀ v : ℝ,
        ∫⁻ t in Ioi 0, ofReal (t ^ (σ - 1)) * (ofReal (exp (-exp v)) * WEnn m (t * exp (-v))) =
        ofReal (exp (-exp v) * exp (σ * v)) * ofReal (Gamma σ ^ (m + 1)) := fun v ↦ by
      have hc : ∀ t : ℝ, ofReal (t ^ (σ - 1)) * (ofReal (exp (-exp v)) * WEnn m (t * exp (-v))) =
          ofReal (exp (-exp v)) * (ofReal (t ^ (σ - 1)) * WEnn m (exp (-v) * t)) := fun t ↦ by
        rw [mul_comm t, mul_left_comm]
      simp_rw [hc]
      rw [lintegral_const_mul' _ _ ofReal_ne_top, lintegral_mellin_scale (exp_pos (-v)) (WEnn m),
        ih, ← mul_assoc, ← ofReal_mul (exp_pos _).le, ← exp_mul,
        show (-v) * (-σ) = σ * v by ring]
    simp_rw [hinner]
    rw [lintegral_mul_const' _ _ ofReal_ne_top]
    have houter : ∫⁻ v : ℝ, ofReal (exp (-exp v) * exp (σ * v)) = ofReal (Gamma σ) := by
      rw [← lintegral_exp_neg_mul_rpow σ hσ, lintegral_comp_exp_Ioi]
      refine lintegral_congr fun v ↦ ?_
      rw [← ofReal_mul (exp_pos _).le]; congr 1
      rw [← exp_mul, ← exp_add, ← exp_add, ← exp_add]; congr 1; ring
    rw [houter, ← ofReal_mul (Gamma_pos_of_pos hσ).le, ← pow_succ']

lemma WEnn_le_mellin (m : ℕ) (σ : ℝ) (hσ : 0 < σ) (t : ℝ) (ht : 0 < t) :
    WEnn m t ≤ ofReal (σ * Gamma σ ^ (m + 1) * t ^ (-σ)) := by
  have hrpow : ∫⁻ u in Ioc 0 t, ofReal (u ^ (σ - 1)) = ofReal (t ^ σ / σ) := by
    have hint : IntegrableOn (fun u : ℝ ↦ u ^ (σ - 1)) (Ioc 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · rw [← intervalIntegral.integral_of_le ht.le, integral_rpow (Or.inl (by linarith)),
        sub_add_cancel, zero_rpow hσ.ne', sub_zero]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact rpow_nonneg hu.1.le _
  have hle : ofReal (t ^ σ / σ) * WEnn m t ≤ ofReal (Gamma σ ^ (m + 1)) := by
    have hm : Measurable (fun u : ℝ ↦ ofReal (u ^ (σ - 1))) :=
      measurable_ofReal.comp (measurable_id.pow_const _)
    calc ofReal (t ^ σ / σ) * WEnn m t
        = ∫⁻ u in Ioc 0 t, ofReal (u ^ (σ - 1)) * WEnn m t := by
          rw [← hrpow, ← lintegral_mul_const (WEnn m t) hm]
      _ ≤ ∫⁻ u in Ioc 0 t, ofReal (u ^ (σ - 1)) * WEnn m u :=
          setLIntegral_mono' measurableSet_Ioc fun _ hu ↦ mul_le_mul_right (WEnn_anti m hu.2) _
      _ ≤ ∫⁻ u in Ioi 0, ofReal (u ^ (σ - 1)) * WEnn m u := lintegral_mono_set Ioc_subset_Ioi_self
      _ = ofReal (Gamma σ ^ (m + 1)) := WEnn_lintegral_mellin m σ hσ
  have hinv : ofReal (σ * t ^ (-σ)) * ofReal (t ^ σ / σ) = 1 := by
    rw [← ofReal_mul (by positivity),
      show σ * t ^ (-σ) * (t ^ σ / σ) = 1 by
        rw [rpow_neg ht.le]; field_simp [hσ.ne', (Real.rpow_pos_of_pos ht σ).ne'], ofReal_one]
  calc WEnn m t = ofReal (σ * t ^ (-σ)) * (ofReal (t ^ σ / σ) * WEnn m t) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ofReal (σ * t ^ (-σ)) * ofReal (Gamma σ ^ (m + 1)) := mul_le_mul_right hle _
    _ = ofReal (σ * Gamma σ ^ (m + 1) * t ^ (-σ)) := by
        rw [← ofReal_mul (by positivity)]; congr 1; ring

lemma WEnn_lt_top (m : ℕ) (t : ℝ) (ht : 0 < t) : WEnn m t < ⊤ :=
  lt_of_le_of_lt (WEnn_le_mellin m 1 one_pos t ht) ofReal_lt_top

lemma WKer_int (m : ℕ) (t : ℝ) (ht : 0 < t) : Integrable (WKer m t) :=
  ⟨((WKer_cont m).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable, by
    rw [HasFiniteIntegral,
      lintegral_congr fun u ↦ Real.enorm_eq_ofReal (show 0 ≤ WKer m t u from (exp_pos _).le)]
    exact WEnn_lt_top m t ht⟩

lemma WFun_nonneg (m : ℕ) (t : ℝ) : 0 ≤ WFun m t := integral_nonneg fun _ ↦ (exp_pos _).le

lemma ofReal_WFun (m : ℕ) (t : ℝ) (ht : 0 < t) : ofReal (WFun m t) = WEnn m t :=
  ofReal_integral_eq_lintegral_ofReal (WKer_int m t ht) (Eventually.of_forall fun _ ↦ (exp_pos _).le)

lemma WFun_toReal (m : ℕ) (t : ℝ) (ht : 0 < t) : WFun m t = (WEnn m t).toReal := by
  rw [← ofReal_WFun m t ht, toReal_ofReal (WFun_nonneg m t)]

lemma WFun_le_mellin (m : ℕ) (σ : ℝ) (hσ : 0 < σ) (t : ℝ) (ht : 0 < t) :
    WFun m t ≤ σ * Gamma σ ^ (m + 1) * t ^ (-σ) := by
  rw [WFun_toReal m t ht]
  have h1 := toReal_mono ofReal_ne_top (WEnn_le_mellin m σ hσ t ht)
  rwa [toReal_ofReal (by have := Gamma_pos_of_pos hσ; positivity)] at h1

lemma WFun_succ (m : ℕ) (t : ℝ) (ht : 0 < t) :
    WFun (m + 1) t = ∫ v : ℝ, exp (-exp v) * WFun m (t * exp (-v)) := by
  unfold WFun
  let e := pi0 m
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  rw [← he.integral_comp' (g := WKer (m + 1) t)]
  have hint : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ WKer (m + 1) t (e.symm p)) :=
    (he.integrable_comp_emb e.symm.measurableEmbedding).mpr (WKer_int (m + 1) t ht)
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only [e]; simp_rw [WKer_succ_symm]; exact integral_const_mul _ _

lemma WFun_scale_int {m : ℕ} {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (WFun m (a * x) : ℂ)) (Ioi 0) := by
  refine ⟨?_, ?_⟩
  · have hm : Measurable fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • ((WEnn m (a * x)).toReal : ℂ) :=
      (continuous_ofReal.measurable.pow_const _).smul
        (continuous_ofReal.measurable.comp (measurable_toReal.comp
          ((WEnn_meas m).comp (measurable_const.mul measurable_id))))
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [WFun_toReal m _ (mul_pos ha hx)]
  · rw [HasFiniteIntegral]
    have hc : ∫⁻ (x : ℝ) in Ioi 0, ‖(x : ℂ) ^ (s - 1) • (WFun m (a * x) : ℂ)‖ₑ =
        ∫⁻ (x : ℝ) in Ioi 0, ofReal (x ^ (s.re - 1)) * WEnn m (a * x) :=
      setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [smul_eq_mul, enorm_mul, ← ofReal_WFun m _ (mul_pos ha hx),
          ← ofReal_norm, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re,
          ← ofReal_norm, norm_real, norm_of_nonneg (WFun_nonneg m _)]
    rw [hc, lintegral_mellin_scale ha (WEnn m), WEnn_lintegral_mellin m s.re hs]
    exact ENNReal.mul_lt_top ofReal_lt_top ofReal_lt_top

lemma WFun_hasMellin (m : ℕ) (s : ℂ) (hs : 0 < s.re) :
    HasMellin (fun t : ℝ ↦ (WFun m t : ℂ)) s (Complex.Gamma s ^ (m + 1)) := by
  refine ⟨by simpa only [MellinConvergent, one_mul] using WFun_scale_int (m := m) one_pos hs, ?_⟩
  induction m with
  | zero =>
    simp only [zero_add, pow_one, WFun_zero]
    rw [Gamma_eq_integral hs, GammaIntegral_eq_mellin]
  | succ m ih =>
    unfold mellin
    have hstep : ∫ (t : ℝ) in Ioi 0, (t : ℂ) ^ (s - 1) • (WFun (m + 1) t : ℂ) =
        ∫ (t : ℝ) in Ioi 0, ∫ v : ℝ,
          (t : ℂ) ^ (s - 1) * ((exp (-exp v) : ℂ) * (WFun m (t * exp (-v)) : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [WFun_succ m t ht, smul_eq_mul]
      have hv : Integrable (fun v : ℝ ↦ exp (-exp v) * WFun m (t * exp (-v))) := by
        refine ⟨?_, ?_⟩
        · have hm : Measurable fun v : ℝ ↦ exp (-exp v) * (WEnn m (t * exp (-v))).toReal :=
            exp_neg_exp_meas.mul (measurable_toReal.comp ((WEnn_meas m).comp (by fun_prop)))
          refine hm.aestronglyMeasurable.congr (Eventually.of_forall fun v ↦ ?_)
          dsimp only; rw [WFun_toReal m _ (mul_pos ht (exp_pos _))]
        · rw [HasFiniteIntegral]
          have hc : ∫⁻ v : ℝ, ‖exp (-exp v) * WFun m (t * exp (-v))‖ₑ = WEnn (m + 1) t := by
            rw [WEnn_succ]
            exact lintegral_congr fun v ↦ by
              rw [Real.enorm_eq_ofReal (mul_nonneg (exp_pos _).le (WFun_nonneg _ _)),
                ofReal_mul (exp_pos _).le, ofReal_WFun m _ (mul_pos ht (exp_pos _))]
          rw [hc]; exact WEnn_lt_top (m + 1) t ht
      have hof : ((∫ v : ℝ, exp (-exp v) * WFun m (t * exp (-v)) : ℝ) : ℂ) =
          ∫ v : ℝ, ((exp (-exp v) * WFun m (t * exp (-v)) : ℝ) : ℂ) := by
        simpa [ofRealCLM_apply] using (ofRealCLM.integral_comp_comm hv).symm
      rw [hof, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun v ↦ by simp [Complex.ofReal_mul])
    rw [hstep]
    have hprod : Integrable (fun p : ℝ × ℝ ↦
        (p.1 : ℂ) ^ (s - 1) * ((exp (-exp p.2) : ℂ) * (WFun m (p.1 * exp (-p.2)) : ℂ)))
        ((volume.restrict (Ioi 0)).prod volume) := by
      have hfst : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi 0)).prod volume), p.1 ∈ Ioi (0 : ℝ) :=
        Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem measurableSet_Ioi)
      refine ⟨?_, ?_⟩
      · have hm : Measurable fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (s - 1) *
            ((exp (-exp p.2) : ℂ) * ((WEnn m (p.1 * exp (-p.2))).toReal : ℂ)) :=
          ((continuous_ofReal.measurable.comp measurable_fst).pow_const _).mul
            ((continuous_ofReal.measurable.comp (exp_neg_exp_meas.comp measurable_snd)).mul
              (continuous_ofReal.measurable.comp (measurable_toReal.comp (WEnn_prod_meas m))))
        refine hm.aestronglyMeasurable.congr ?_
        filter_upwards [hfst] with p hp; rw [WFun_toReal m _ (mul_pos hp (exp_pos _))]
      · rw [HasFiniteIntegral]
        have hm : Measurable fun p : ℝ × ℝ ↦ ofReal (p.1 ^ (s.re - 1)) *
            (ofReal (exp (-exp p.2)) * WEnn m (p.1 * exp (-p.2))) :=
          (measurable_ofReal.comp (measurable_fst.pow_const _)).mul
            ((measurable_ofReal.comp (exp_neg_exp_meas.comp measurable_snd)).mul (WEnn_prod_meas m))
        have hc : ∫⁻ p : ℝ × ℝ, ‖(p.1 : ℂ) ^ (s - 1) *
                ((exp (-exp p.2) : ℂ) * (WFun m (p.1 * exp (-p.2)) : ℂ))‖ₑ
              ∂((volume.restrict (Ioi 0)).prod volume) =
            ∫⁻ p : ℝ × ℝ, ofReal (p.1 ^ (s.re - 1)) *
                (ofReal (exp (-exp p.2)) * WEnn m (p.1 * exp (-p.2)))
              ∂((volume.restrict (Ioi 0)).prod volume) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hfst] with p hp
          rw [enorm_mul, enorm_mul, ← ofReal_norm, norm_cpow_eq_rpow_re_of_pos hp,
            sub_re, one_re, ← ofReal_norm, norm_real,
            norm_of_nonneg (exp_pos _).le, ← ofReal_norm, norm_real,
            norm_of_nonneg (WFun_nonneg _ _), ofReal_WFun m _ (mul_pos hp (exp_pos _))]
        rw [hc, lintegral_prod _ hm.aemeasurable]
        simp_rw [lintegral_const_mul' _ _ ofReal_ne_top, ← WEnn_succ]
        rw [WEnn_lintegral_mellin (m + 1) s.re hs]; exact ofReal_lt_top
    rw [integral_integral_swap hprod]
    have hinner : ∀ v : ℝ,
        ∫ (t : ℝ) in Ioi 0, (t : ℂ) ^ (s - 1) * ((exp (-exp v) : ℂ) * (WFun m (t * exp (-v)) : ℂ)) =
        ((exp (-exp v) : ℂ) * ((exp (-v) : ℝ) : ℂ) ^ (-s)) * Complex.Gamma s ^ (m + 1) := fun v ↦ by
      have hc : ∀ t : ℝ, (t : ℂ) ^ (s - 1) * ((exp (-exp v) : ℂ) * (WFun m (t * exp (-v)) : ℂ)) =
          (exp (-exp v) : ℂ) * ((t : ℂ) ^ (s - 1) • (WFun m (t * exp (-v)) : ℂ)) := fun t ↦ by
        rw [smul_eq_mul]; ring
      simp_rw [hc]; rw [integral_const_mul]
      have hsc := mellin_comp_mul_right (fun t : ℝ ↦ (WFun m t : ℂ)) s (exp_pos (-v))
      unfold mellin at hsc ih; rw [hsc, ih, smul_eq_mul]; ring
    simp_rw [hinner]; rw [integral_mul_const]
    have houter : ∫ v : ℝ, (exp (-exp v) : ℂ) * ((exp (-v) : ℝ) : ℂ) ^ (-s) = Complex.Gamma s := by
      rw [Gamma_eq_integral hs, GammaIntegral_eq_mellin, mellin,
        ← range_exp, ← Set.image_univ, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
          (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn,
        Measure.restrict_univ]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [abs_of_pos (exp_pos v), real_smul, smul_eq_mul]
      simp_rw [ofReal_exp]
      rw [cpow_def_of_ne_zero (exp_ne_zero _),
        cpow_def_of_ne_zero (exp_ne_zero _),
        log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]),
        log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
      push_cast
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [houter, ← pow_succ']

end KernelW


section ThetaMellin

lemma WFun_contOn (m : ℕ) : ContinuousOn (WFun m) (Ioi 0) := by
  intro t₀ ht₀
  have ht0 : 0 < t₀ := ht₀
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_of_dominated (bound := WKer m (t₀ / 2)) ?_ ?_ (WKer_int m (t₀ / 2) (by linarith)) ?_
  · exact Eventually.of_forall fun t ↦ ((WKer_cont m).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [(isOpen_Ioi.mem_nhds (show t₀ / 2 < t₀ by linarith))] with t ht
    refine Eventually.of_forall fun u ↦ ?_
    unfold WKer; rw [Real.norm_of_nonneg (exp_pos _).le]; gcongr; exact ht.le
  · exact Eventually.of_forall fun u ↦ ((WKer_cont m).comp (continuous_id.prodMk continuous_const)).continuousAt

theorem theta_mellin_right
    (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ContinuousOn θ (Set.Ioi 0) ∧
      ∀ s : ℂ, s.re = (d : ℝ) + 6 → HasMellin θ s (Complex.Gamma s ^ d * E.LSeries s) := by
  intro d W θ
  have hL6 : LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 6 := lseries_summable_six K E
  have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel Module.finrank_pos
  have hW_eq : W = WFun (d - 1) := rfl
  have hL_norm : ∀ σ : ℝ, 6 ≤ σ →
      Summable (fun n : ℕ ↦ ‖(E.LFunction n : ℂ)‖ * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ))) :=
    fun σ hσ ↦ (hL6.of_re_le_re (s' := (σ : ℂ)) (by simpa using hσ)).norm.congr fun n ↦ by
      by_cases hn : n = 0
      · simp [LSeries.term, hn]
      · simp only [LSeries.term, hn, ↓reduceIte, rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
        rw [norm_mul, norm_inv, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          ofReal_re]
  have hθ_cont : ContinuousOn θ (Ioi 0) := by
    intro x₀ hx₀
    have hx0 : 0 < x₀ := hx₀
    let U : Set ℝ := Ioi (x₀ / 2)
    have hU : ContinuousOn θ U := by
      let A : ℝ := 6 * Gamma 6 ^ d * (x₀ / 2) ^ (-(6 : ℝ))
      refine continuousOn_tsum (u := fun n : ℕ ↦ A * (‖(E.LFunction n : ℂ)‖ *
          (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(6 : ℝ))))) ?_ ((hL_norm 6 le_rfl).mul_left A) ?_
      · intro n
        by_cases hn : n = 0
        · subst hn; simp only [ArithmeticFunction.map_zero, Int.cast_zero, zero_mul]; exact continuousOn_const
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          refine continuousOn_const.mul (continuous_ofReal.comp_continuousOn ?_)
          exact (WFun_contOn (d - 1)).comp (continuousOn_const.mul continuousOn_id)
            fun x hx ↦ mul_pos hn_pos (lt_trans (by linarith) hx)
      · intro n x hx
        by_cases hn : n = 0
        · subst hn; simp
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have hx_pos : 0 < x := lt_trans (by linarith) hx
          rw [hW_eq, norm_mul, norm_real, norm_of_nonneg (WFun_nonneg (d - 1) _)]
          have hWle := WFun_le_mellin (d - 1) 6 (by norm_num) (n * x) (mul_pos hn_pos hx_pos)
          rw [hd_eq, mul_rpow hn_pos.le hx_pos.le] at hWle
          have hpow : x ^ (-(6 : ℝ)) ≤ (x₀ / 2) ^ (-(6 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (le_of_lt hx) (by norm_num)
          have hG0 : 0 ≤ 6 * Gamma 6 ^ d := by have := Gamma_pos_of_pos (show (0 : ℝ) < 6 by norm_num); positivity
          simp only [hn, ↓reduceIte]
          calc ‖(E.LFunction n : ℂ)‖ * WFun (d - 1) (n * x)
              ≤ ‖(E.LFunction n : ℂ)‖ * (6 * Gamma 6 ^ d * ((n : ℝ) ^ (-(6 : ℝ)) * x ^ (-(6 : ℝ)))) :=
                mul_le_mul_of_nonneg_left hWle (norm_nonneg _)
            _ ≤ ‖(E.LFunction n : ℂ)‖ * (6 * Gamma 6 ^ d * ((n : ℝ) ^ (-(6 : ℝ)) * (x₀ / 2) ^ (-(6 : ℝ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hpow (rpow_nonneg hn_pos.le _)) hG0) (norm_nonneg _)
            _ = A * (‖(E.LFunction n : ℂ)‖ * (n : ℝ) ^ (-(6 : ℝ))) := by dsimp only [A]; ring
    exact (hU.continuousAt (isOpen_Ioi.mem_nhds (show x₀ / 2 < x₀ by linarith))).continuousWithinAt
  refine ⟨hθ_cont, fun s hs ↦ ?_⟩
  have hs6 : (6 : ℝ) ≤ s.re := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hs0 : 0 < s.re := by linarith
  let F : ℕ → ℝ → ℂ := fun n x ↦ (x : ℂ) ^ (s - 1) • ((E.LFunction n : ℂ) * (W (n * x) : ℂ))
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi 0) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; exact integrableOn_zero.congr_fun (fun _ _ ↦ by simp [F]) measurableSet_Ioi
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      refine ((WFun_scale_int (m := d - 1) hn_pos hs0).smul (E.LFunction n : ℂ)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      simp only [F, hW_eq, Pi.smul_apply, smul_eq_mul]; ring
  have hF_norm_eq : ∀ n : ℕ, ∫ x in Ioi 0, ‖F n x‖ =
      Gamma s.re ^ d *
        (‖(E.LFunction n : ℂ)‖ * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re))) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp [F]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have henn : ∫⁻ x in Ioi 0, ofReal ‖F n x‖ =
          ofReal (‖(E.LFunction n : ℂ)‖ * ((n : ℝ) ^ (-s.re) * Gamma s.re ^ d)) := by
        have hcongr : ∫⁻ x in Ioi 0, ofReal ‖F n x‖ = ofReal ‖(E.LFunction n : ℂ)‖ *
              ∫⁻ x in Ioi 0, ofReal (x ^ (s.re - 1)) * WEnn (d - 1) (n * x) := by
          rw [← lintegral_const_mul' _ _ ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
          simp only [F, hW_eq, smul_eq_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx,
            sub_re, one_re, norm_real, norm_of_nonneg (WFun_nonneg (d - 1) _)]
          rw [ofReal_mul (rpow_nonneg hx.le _), ofReal_mul (norm_nonneg _),
            ofReal_WFun (d - 1) _ (mul_pos hn_pos hx), mul_left_comm]
        rw [hcongr, lintegral_mellin_scale hn_pos (WEnn (d - 1)),
          WEnn_lintegral_mellin (d - 1) s.re hs0, hd_eq,
          ← ofReal_mul (rpow_nonneg hn_pos.le _), ← ofReal_mul (norm_nonneg _)]
      have hof := ofReal_integral_eq_lintegral_ofReal (hF_int n).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
      rw [henn] at hof
      have hval := (ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (mul_nonneg (rpow_nonneg hn_pos.le _)
          (pow_nonneg (Gamma_pos_of_pos hs0).le _)))).mp hof
      rw [hval]; simp only [hn, ↓reduceIte]; ring
  have hF_norm_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi 0, ‖F n x‖) := by
    simp_rw [hF_norm_eq]; exact (hL_norm s.re hs6).mul_left _
  have htsum_eq : ∀ x : ℝ, ∑' n : ℕ, F n x = (x : ℂ) ^ (s - 1) • θ x := fun x ↦ by
    simp only [F, θ, smul_eq_mul, tsum_mul_left]
  have hconv_θ : MellinConvergent θ s := by
    refine ⟨(continuous_ofReal.measurable.pow_const _).aestronglyMeasurable.smul
      (hθ_cont.aestronglyMeasurable measurableSet_Ioi), ?_⟩
    rw [HasFiniteIntegral]
    have hle : ∫⁻ (x : ℝ) in Ioi 0, ‖(x : ℂ) ^ (s - 1) • θ x‖ₑ ≤
        ∑' n : ℕ, ∫⁻ (x : ℝ) in Ioi 0, ‖F n x‖ₑ := by
      rw [← lintegral_tsum (fun n ↦ (hF_int n).1.enorm)]
      exact setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun x _ ↦
        htsum_eq x ▸ enorm_tsum_le_tsum_enorm)
    refine lt_of_le_of_lt hle ?_
    have hterm_enorm : ∀ n : ℕ, ∫⁻ (x : ℝ) in Ioi 0, ‖F n x‖ₑ =
        ofReal (∫ x in Ioi 0, ‖F n x‖) := fun n ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal (hF_int n).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun _ ↦ (ofReal_norm _).symm
    simp_rw [hterm_enorm]
    rw [← ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_sum]
    exact ofReal_lt_top
  refine ⟨hconv_θ, ?_⟩
  unfold mellin
  simp_rw [← htsum_eq]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  have hterm_int : ∀ n : ℕ, ∫ x in Ioi 0, F n x =
      Complex.Gamma s ^ d * LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s n := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp [F, LSeries.term]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have h1 : ∫ x in Ioi 0, F n x = (E.LFunction n : ℂ) *
          mellin (fun x : ℝ ↦ (W (n * x) : ℂ)) s := by
        unfold mellin; rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp only [F, smul_eq_mul]; ring
      rw [h1, hW_eq, mellin_comp_mul_left (fun x : ℝ ↦ (WFun (d - 1) x : ℂ)) s hn_pos,
        (WFun_hasMellin (d - 1) s hs0).2, hd_eq, smul_eq_mul, ofReal_natCast]
      simp_rw [cpow_neg]
      simp only [LSeries.term, hn, ↓reduceIte, div_eq_mul_inv]; ring
  simp_rw [hterm_int, tsum_mul_left]; rfl

end ThetaMellin

end MellinSection

end OMA_CrudeMellin

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R3.H1 :=
  fun K _ _ _ E _ => OMA_CrudeMellin.theta_mellin_right K E
