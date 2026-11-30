import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.Analysis.PSeries

/-!
# Crude absolute convergence and nonvanishing of elliptic curve L-series over number fields
-/

namespace OMA_NFCrude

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

theorem lseries_eventually_ne_zero
    (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    ∃ σ : ℝ, LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) σ ∧ E.LFunction 1 = 1 := by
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
  have hL1 : E.LFunction 1 = 1 := by
    rw [hL_eq]
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (hconv 1)
    rw [← hS S le_rfl]
    clear hS hconv
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih =>
      rw [Finset.prod_insert hv, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one,
        Finset.sum_singleton, ih, mul_one, ofPowerSeries_apply_one, hps0 v]
  refine ⟨6, ?_, hL1⟩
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

theorem eventually_ne_zero
    (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) :
    ∀ᶠ x : ℝ in Filter.atTop, L (x : ℂ) ≠ 0 := by
  obtain ⟨σ, hsum, h1⟩ := lseries_eventually_ne_zero K E
  have habs : LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (E.LFunction n : ℂ)) < ⊤ :=
    lt_of_le_of_lt hsum.abscissaOfAbsConv_le (EReal.coe_lt_top _)
  have htend : Filter.Tendsto (fun x : ℝ ↦ E.LSeries (x : ℂ)) Filter.atTop (nhds (1 : ℂ)) := by
    have h := LSeries.tendsto_atTop habs
    simpa [WeierstrassCurve.LSeries, Function.comp_def, h1] using h
  have hev_ne : ∀ᶠ x : ℝ in Filter.atTop, E.LSeries (x : ℂ) ≠ 0 :=
    htend.eventually_ne one_ne_zero
  have hev_gt : ∀ᶠ x : ℝ in Filter.atTop, (3 / 2 : ℝ) < x :=
    Filter.eventually_gt_atTop (3 / 2)
  filter_upwards [hev_ne, hev_gt] with x hx hgt
  rw [hL.2 (x : ℂ) (by simpa using hgt)]
  exact hx

theorem exists_gt_ne_zero
    (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) :
    ∃ x : ℝ, 3 / 2 < x ∧ L (x : ℂ) ≠ 0 :=
  ((Filter.eventually_gt_atTop (3 / 2)).and (eventually_ne_zero K E L hL)).exists

end OMA_NFCrude

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4.H1 := by
  intro K _ _ _ E _ L hL
  obtain ⟨σ, hsum, _⟩ := OMA_NFCrude.lseries_eventually_ne_zero K E
  obtain ⟨x, hx, hne⟩ := ((Filter.eventually_gt_atTop (max (3 / 2 : ℝ) σ)).and
    (OMA_NFCrude.eventually_ne_zero K E L hL)).exists
  have hx32 : (3 / 2 : ℝ) < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxσ : σ < x := lt_of_le_of_lt (le_max_right _ _) hx
  have hAnE : AnalyticAt ℂ E.LSeries (x : ℂ) :=
    LSeries_analyticOnNhd (fun n : ℕ ↦ (E.LFunction n : ℂ)) (x : ℂ)
      (lt_of_le_of_lt hsum.abscissaOfAbsConv_le (by simpa using hxσ))
  have hEq : L =ᶠ[nhds (x : ℂ)] E.LSeries :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simpa using hx32)) fun z hz ↦ hL.2 z hz
  have hAn : AnalyticAt ℂ L (x : ℂ) := hAnE.congr hEq.symm
  have hz : meromorphicOrderAt L (x : ℂ) = 0 := by
    rw [hAn.meromorphicOrderAt_eq, hAn.analyticOrderAt_eq_zero.mpr hne]
    rfl
  have hfin : meromorphicOrderAt L 1 ≠ ⊤ :=
    (hL.1.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨_, by rw [hz]; simp⟩) 1
  obtain ⟨g, hg, hg0, hfact⟩ := (meromorphicOrderAt_ne_top_iff (hL.1 1)).mp hfin
  have hgt : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)) (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 1 {1}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_one.mpr (ne_of_gt ht)
  have hg_ne : ∀ᶠ z : ℂ in nhdsWithin 1 {1}ᶜ, g z ≠ 0 :=
    (hg.continuousAt.tendsto.eventually_ne hg0).filter_mono nhdsWithin_le_nhds
  have hL_ne : ∀ᶠ z : ℂ in nhdsWithin 1 {1}ᶜ, L z ≠ 0 := by
    filter_upwards [hfact, hg_ne, self_mem_nhdsWithin] with z hfz hgz hz1
    rw [hfz, smul_eq_mul]
    exact mul_ne_zero (zpow_ne_zero _ (sub_ne_zero.mpr hz1)) hgz
  exact hgt.eventually hL_ne
