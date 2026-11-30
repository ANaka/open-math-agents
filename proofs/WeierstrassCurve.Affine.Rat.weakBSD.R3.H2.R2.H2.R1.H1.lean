import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1
import Mathlib

/-!
Analytic order zero of `L(E_n, s)` at `s = 1` for congruent number curves `E_n : y^2 = x^3 - n^2 x`
forces the level-32 modular symbol `symbol n` to be nonzero.

Self-contained proof:
1. Local Euler factors and model invariance for good and additive reduction.
2. CM point counts for `y^2 = x^3 - D n^2 x` (`D = 1, 4`) and `GaussianInt` Hecke coefficients.
3. 2D Poisson summation and twisted theta functional equations for odd and even twists.
4. Mellin transform continuation, central values, and positivity of the base period `omega0`.
5. Fourier primitive, Fricke reflection, quarter-translation, and radial cusp limits.
6. Iterated Birch twist, eighth-translation, and the congruent number symbol algorithm.
-/

namespace OMA_CongSymbol

open ArithmeticFunction Complex Filter IsDedekindDomain IsDiscreteValuationRing IsLocalRing
  NumberField Polynomial WeierstrassCurve
open scoped BigOperators Topology

/- Section 1: Local Euler factors and model invariance (good and additive reduction) -/

section LocalEuler

lemma constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold localPowerSeries; simp

lemma card_residueField_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr ((ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans PadicInt.residueField).toEquiv, Nat.card_zmod]

lemma isMultiplicative_LFunction (W : WeierstrassCurve ℚ) : W.LFunction.IsMultiplicative := by
  classical
  refine isMultiplicative_eulerProduct (R := ℤ) _ (fun v ↦ ?_)
  unfold localEulerFactor
  exact isMultiplicative_ofPowerSeries_of_isPrimePow _
    (by rw [card_residueField_rat v]; exact (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow) _ (constantCoeff_localPowerSeries _ _)

lemma mul_apply_prime_pow {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ x ∈ Finset.range (k + 1), f (p ^ x) * g (p ^ (k - x)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b), Nat.sum_divisors_prime_pow hp]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hp.pos]

lemma mul_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R) {p : ℕ} (hp : p.Prime)
    (hg : ∀ j, g (p ^ j) = if j = 0 then 1 else 0) (k : ℕ) : (f * g) (p ^ k) = f (p ^ k) := by
  rw [mul_apply_prime_pow f g hp, Finset.sum_eq_single k]
  · rw [Nat.sub_self, hg 0, if_pos rfl, mul_one]
  · intro b hb hbk; have := Finset.mem_range.mp hb; rw [hg, if_neg (by omega), mul_zero]
  · intro h; simp at h

lemma prod_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] {ι : Type*} (f : ι → ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (s : Finset ι) (h : ∀ i ∈ s, ∀ j, f i (p ^ j) = if j = 0 then 1 else 0) (j : ℕ) :
    (∏ i ∈ s, f i) (p ^ j) = if j = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    rcases Nat.eq_zero_or_pos j with rfl | hj; · simp
    · simp [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow hj.ne' hp.one_lt).ne', hj.ne']
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_apply_prime_pow_of_trivial _ _ hp (fun j ↦ ih (fun i' hi' ↦ h i' (Finset.mem_insert_of_mem hi')) j)]
    exact h i (Finset.mem_insert_self i s) j

lemma LFunction_prime_pow (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm p : HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
        ((Rat.HeightOneSpectrum.primesEquiv.symm p : HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) := by
  classical
  set v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p with hv₀
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦ Nat.card (ResidueField (v.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v ↦
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have hnorth : Northcott q := ⟨fun n ↦ by
    simp only [q, card_residueField_rat]
    exact (Set.finite_Iic n).preimage fun v _ w _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)⟩
  have hF : ∀ v, (F v).constantCoeff = 1 := fun v ↦ constantCoeff_localPowerSeries _ _
  obtain ⟨s, hs, hv₀s⟩ := ((tendsTo_eulerProduct_ofPowerSeries q F hF ((p : ℕ) ^ k)).and (eventually_ge_atTop {v₀})).exists
  have hq : ∀ v, q v = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := card_residueField_rat
  rw [show E.LFunction ((p : ℕ) ^ k) = (∏ i ∈ s, ofPowerSeries (q i) (F i)) ((p : ℕ) ^ k) from hs.symm,
    ← Finset.mul_prod_erase s _ (Finset.singleton_subset_iff.mp hv₀s),
    mul_apply_prime_pow_of_trivial _ _ p.2 (prod_apply_prime_pow_of_trivial _ p.2 _ ?_)]
  · rw [show q v₀ = (p : ℕ) by rw [hq, hv₀, Equiv.apply_symm_apply], ofPowerSeries_apply_pow p.2.one_lt]
  · intro i hi j
    have hne : ((Rat.HeightOneSpectrum.primesEquiv i : Nat.Primes) : ℕ) ≠ p := fun h ↦
      (Finset.mem_erase.mp hi).1 (by rw [hv₀, Equiv.eq_symm_apply]; exact Subtype.ext h)
    rw [hq i]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hF i]
    · rw [if_neg hj.ne', ofPowerSeries_apply (Rat.HeightOneSpectrum.primesEquiv i).2.one_lt, Function.extend_apply']
      · rfl
      · rintro ⟨t, ht⟩
        have ht0 : t ≠ 0 := by rintro rfl; rw [pow_zero] at ht; exact (Nat.one_lt_pow hj.ne' p.2.one_lt).ne ht
        exact hne ((Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.primesEquiv i).2 p.2).mp
          ((Rat.HeightOneSpectrum.primesEquiv i).2.dvd_of_dvd_pow (ht ▸ dvd_pow_self _ ht0)))

lemma coeff_of_quadratic_mul_eq_one (a c : ℤ) (S : PowerSeries ℤ)
    (h : ((1 - C a * X + C c * X ^ 2 : ℤ[X]) : PowerSeries ℤ) * S = 1) :
    PowerSeries.coeff 0 S = 1 ∧ PowerSeries.coeff 1 S = a ∧
      ∀ k, PowerSeries.coeff (k + 2) S = a * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S := by
  have hS : S = 1 + PowerSeries.X * (PowerSeries.C a * S - PowerSeries.C c * (PowerSeries.X * S)) := by
    have h'' : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2) * S = 1 := by
      simpa only [coe_add, coe_sub, Polynomial.coe_mul, coe_C, coe_X, coe_pow, coe_one] using h
    linear_combination h''
  have hsucc : ∀ n, PowerSeries.coeff (n + 1) S = a * PowerSeries.coeff n S - c * PowerSeries.coeff n (PowerSeries.X * S) := fun n ↦ by
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
  have h0 : PowerSeries.coeff 0 S = 1 := by
    conv_lhs => rw [hS]; rw [map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one, if_pos rfl, add_zero]
  exact ⟨h0, by rw [hsucc 0, h0, PowerSeries.coeff_zero_X_mul]; ring,
    fun k ↦ by rw [show k + 2 = (k + 1) + 1 from rfl, hsucc (k + 1), PowerSeries.coeff_succ_X_mul]⟩

section DVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

lemma val_le_one_iff_mem_range (x : K) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K x ≤ 1 ↔ x ∈ (algebraMap R K).range := by
  constructor
  · intro hx
    obtain ⟨n, d, hnd⟩ := (IsDiscreteValuationRing.maximalIdeal R).exists_primeCompl_mul_eq_of_integer x hx
    have hd_unit : IsUnit (d : R) := (notMem_maximalIdeal (R := R)).mp d.2
    refine ⟨n * hd_unit.unit⁻¹, ?_⟩
    apply mul_right_cancel₀ (show algebraMap R K d ≠ 0 from fun h0 ↦
      d.2 (by rw [IsFractionRing.injective R K (h0.trans (map_zero _).symm)]; exact (IsLocalRing.maximalIdeal R).zero_mem))
    rw [map_mul, mul_assoc, ← map_mul, IsUnit.val_inv_mul, map_one, mul_one]; exact hnd.symm
  · rintro ⟨r, rfl⟩; exact HeightOneSpectrum.valuation_le_one _ r

lemma isMinimal_of_val_Δ_eq_one (W : WeierstrassCurve K) [IsIntegral R W]
    (hΔ : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ = 1) : IsMinimal R W := by
  refine ⟨⟨by simpa using ‹IsIntegral R W›, fun C _ _ ↦ ?_⟩⟩
  change valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R (1 • W)
  rw [one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral R (C • W),
    valuation_Δ_aux_eq_of_isIntegral R W, hΔ, ← integralModel_Δ_eq R (C • W)]
  exact HeightOneSpectrum.valuation_le_one _ (integralModel R (C • W)).Δ

lemma val_u_eq_one_of_isMinimal (W : WeierstrassCurve K) [W.IsElliptic] [IsMinimal R W]
    (C : VariableChange K) [IsMinimal R (C • W)] :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (C.u : K) = 1 := by
  set v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hle : ∀ (W₁ : WeierstrassCurve K) [IsMinimal R W₁] (D : VariableChange K) [IsIntegral R (D • W₁)],
      v (D • W₁).Δ ≤ v W₁.Δ := fun W₁ _ D _ ↦ by
    have h := (IsMinimal.val_Δ_maximal (R := R) (W := W₁)).2 (by simpa using (inferInstance : IsIntegral R (D • W₁)))
    dsimp only at h; rw [one_smul, ← Subtype.coe_le_coe, ← Subtype.coe_le_coe,
      valuation_Δ_aux_eq_of_isIntegral R (D • W₁), valuation_Δ_aux_eq_of_isIntegral R W₁] at h
    exact not_lt.mp fun hlt ↦ not_le_of_gt hlt (h hlt.le)
  have heq : v (C • W).Δ = v W.Δ := le_antisymm (hle W C)
    (by have : IsIntegral R (C⁻¹ • (C • W)) := by simpa [inv_smul_smul] using (inferInstance : IsIntegral R W)
        simpa [inv_smul_smul] using hle (C • W) C⁻¹)
  rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀] at heq
  have hΔ0 : v W.Δ ≠ 0 := (Valuation.ne_zero_iff v).mpr (W.isElliptic_iff.mp inferInstance).ne_zero
  have hu12 : (v (C.u : K)) ^ 12 = 1 := by
    have hinv : (v (C.u : K))⁻¹ ^ 12 = 1 := mul_right_cancel₀ hΔ0 (by rwa [one_mul])
    rwa [inv_pow, inv_eq_one] at hinv
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr C.u.ne_zero)
  rw [← ha] at hu12 ⊢
  have ha12 : a ^ 12 = 1 := WithZero.coe_injective (by simpa [← WithZero.coe_pow] using hu12)
  have h12 : (12 : ℤ) * Multiplicative.toAdd a = 0 := by simpa [toAdd_pow] using congrArg Multiplicative.toAdd ha12
  have ha1 : a = 1 := by simpa using congrArg Multiplicative.ofAdd (show Multiplicative.toAdd a = 0 by omega)
  rw [ha1]; rfl

lemma localPolynomial_eq_one_of_additive (W : WeierstrassCurve K) [W.IsElliptic] [W.HasAdditiveReduction R]
    (D : VariableChange K) : (D • W).localPolynomial R = 1 := by
  classical
  let C := ((D • W).exists_isMinimal R).choose * D
  have hW' : (D • W).minimal R = C • W := by simp [minimal, C, mul_smul]
  have : IsMinimal R (C • W) := hW' ▸ (inferInstance : IsMinimal R ((D • W).minimal R))
  have hu : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C.u : K) = 1 := val_u_eq_one_of_isMinimal W C
  have hadd : ((D • W).minimal R).HasAdditiveReduction R := hW' ▸ ⟨
    by rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one, one_pow, one_mul]
       exact HasAdditiveReduction.badReduction (R := R) (W := W),
    by rw [variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one, one_pow, one_mul]
       exact HasAdditiveReduction.additiveReduction (R := R) (W := W)⟩
  have hnm : ¬ ((D • W).minimal R).HasMultiplicativeReduction R := fun h ↦ hadd.additiveReduction.ne h.multiplicativeReduction
  unfold localPolynomial
  rw [if_neg (fun h ↦ hadd.badReduction.ne h.goodReduction), if_neg (fun h ↦ hnm h.toHasMultiplicativeReduction), if_neg hnm]

lemma vc_point_card_eq {F : Type*} [Field F] (W : Affine F) [W.IsElliptic] (C : VariableChange F) :
    Nat.card (C • W).Point = Nat.card W.Point := by
  have hns : ∀ x y, W.Nonsingular ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ↔
      (C • W).Nonsingular x y := fun x y ↦ by
    rw [← Affine.equation_iff_nonsingular, ← Affine.equation_iff_nonsingular, Affine.equation_iff', Affine.equation_iff']
    have hrel : ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ^ 2 +
        W.a₁ * ((C.u : F) ^ 2 * x + C.r) * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
        W.a₃ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
        (((C.u : F) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x + C.r) ^ 2 + W.a₄ * ((C.u : F) ^ 2 * x + C.r) + W.a₆) =
        (C.u : F) ^ 6 * (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y - (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
      simp only [variableChange_def, Units.val_inv_eq_inv_val]; field_simp [C.u.ne_zero]; ring
    change _ = 0 ↔ _ = 0; rw [hrel, mul_eq_zero, or_iff_right (pow_ne_zero 6 C.u.ne_zero)]
  have hns_inv : ∀ x y, (C • W).Nonsingular ((C⁻¹.u : F) ^ 2 * x + C⁻¹.r)
      ((C⁻¹.u : F) ^ 3 * y + (C⁻¹.u : F) ^ 2 * C⁻¹.s * x + C⁻¹.t) ↔ W.Nonsingular x y := fun x y ↦ by
    rw [← hns, show (C.u : F) ^ 2 * ((C⁻¹.u : F) ^ 2 * x + C⁻¹.r) + C.r = x by
        rw [VariableChange.inv_def]; simp only [Units.val_inv_eq_inv_val]; field_simp [C.u.ne_zero]; ring,
      show (C.u : F) ^ 3 * ((C⁻¹.u : F) ^ 3 * y + (C⁻¹.u : F) ^ 2 * C⁻¹.s * x + C⁻¹.t) +
        (C.u : F) ^ 2 * C.s * ((C⁻¹.u : F) ^ 2 * x + C⁻¹.r) + C.t = y by
        rw [VariableChange.inv_def]; simp only [Units.val_inv_eq_inv_val]; field_simp [C.u.ne_zero]; ring]
  refine Nat.card_congr
    { toFun := fun | .zero => .zero | .some x y h => .some _ _ ((hns x y).mpr h)
      invFun := fun | .zero => .zero | .some x y h => .some _ _ ((hns_inv x y).mpr h)
      left_inv := fun | .zero => rfl | .some x y _ => (by
        simp only [Affine.Point.some.injEq, VariableChange.inv_def, Units.val_inv_eq_inv_val]
        constructor <;> (field_simp [C.u.ne_zero]; ring))
      right_inv := fun | .zero => rfl | .some x y _ => (by
        simp only [Affine.Point.some.injEq, VariableChange.inv_def, Units.val_inv_eq_inv_val]
        constructor <;> (field_simp [C.u.ne_zero]; ring)) }

lemma localPolynomial_of_good_odd (W : WeierstrassCurve K) [W.IsElliptic] [W.HasGoodReduction R]
    (hv2 : (IsDiscreteValuationRing.maximalIdeal R).valuation K 2 = 1) (D : VariableChange K) :
    let q : ℤ := Nat.card (ResidueField R)
    let a : ℤ := q + 1 - Nat.card (W.reduction R).toAffine.Point
    (D • W).localPolynomial R = 1 - C a * X + C q * X ^ 2 := by
  classical
  set v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  let W' := (D • W).minimal R
  let C := ((D • W).exists_isMinimal R).choose * D
  have hW' : W' = C • W := by simp [W', minimal, C, mul_smul]
  have : IsMinimal R (C • W) := hW' ▸ (inferInstance : IsMinimal R W')
  have hu : v (C.u : K) = 1 := val_u_eq_one_of_isMinimal W C
  have hgood' : W'.HasGoodReduction R := hW' ▸ ⟨by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one, one_pow, one_mul]
    exact HasGoodReduction.goodReduction (R := R) (W := W)⟩
  have ha₁ : v W.a₁ ≤ 1 := integralModel_a₁_eq R W ▸ HeightOneSpectrum.valuation_le_one _ _
  have ha₂ : v W.a₂ ≤ 1 := integralModel_a₂_eq R W ▸ HeightOneSpectrum.valuation_le_one _ _
  have ha₃ : v W.a₃ ≤ 1 := integralModel_a₃_eq R W ▸ HeightOneSpectrum.valuation_le_one _ _
  have ha₄ : v W.a₄ ≤ 1 := integralModel_a₄_eq R W ▸ HeightOneSpectrum.valuation_le_one _ _
  have ha₆ : v W.a₆ ≤ 1 := integralModel_a₆_eq R W ▸ HeightOneSpectrum.valuation_le_one _ _
  have h1 : v (W.a₁ + 2 * C.s) ≤ 1 := by
    have h : v (C • W).a₁ ≤ 1 := integralModel_a₁_eq R (C • W) ▸ HeightOneSpectrum.valuation_le_one _ _
    simpa only [variableChange_a₁, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hu, inv_one, one_mul] using h
  have h3 : v (W.a₃ + C.r * W.a₁ + 2 * C.t) ≤ 1 := by
    have h : v (C • W).a₃ ≤ 1 := integralModel_a₃_eq R (C • W) ▸ HeightOneSpectrum.valuation_le_one _ _
    simpa only [variableChange_a₃, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one, one_pow, one_mul] using h
  have h6 : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁) ≤ 1 := by
    have h : v (C • W).a₆ ≤ 1 := integralModel_a₆_eq R (C • W) ▸ HeightOneSpectrum.valuation_le_one _ _
    simpa only [variableChange_a₆, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one, one_pow, one_mul] using h
  have hs : v C.s ≤ 1 := by
    have h2s : v (2 * C.s) ≤ 1 := by rw [show 2 * C.s = (W.a₁ + 2 * C.s) - W.a₁ by ring]; exact (v.map_sub _ _).trans (max_le h1 ha₁)
    rwa [map_mul, hv2, one_mul] at h2s
  have hr : v C.r ≤ 1 := by
    by_contra hr; push Not at hr
    have ht_le_r : v C.t ≤ v C.r := by
      have h2t : v (2 * C.t) ≤ v C.r := by
        rw [show 2 * C.t = (W.a₃ + C.r * W.a₁ + 2 * C.t) - W.a₃ - C.r * W.a₁ by ring]
        refine (v.map_sub _ _).trans (max_le ((v.map_sub _ _).trans (max_le (h3.trans hr.le) (ha₃.trans hr.le))) ?_)
        rw [map_mul]; exact mul_le_of_le_one_right zero_le ha₁
      rwa [map_mul, hv2, one_mul] at h2t
    have hr0 : (0 : WithZero (Multiplicative ℤ)) < v C.r := zero_lt_one.trans hr
    have hr2 : v C.r < v C.r ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hr0 hr
    have hr3 : v C.r ^ 2 < v C.r ^ 3 := by simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hr0 2) hr
    have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁) < v (C.r ^ 3) := by
      rw [map_pow]; refine lt_of_le_of_lt ?_ hr3
      refine (v.map_sub _ _).trans (max_le ((v.map_sub _ _).trans (max_le ((v.map_sub _ _).trans (max_le
        ((v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le (ha₆.trans (hr.trans hr2).le)
          (by rw [map_mul]; exact (mul_le_of_le_one_right zero_le ha₄).trans hr2.le)))
          (by rw [map_mul, map_pow]; exact mul_le_of_le_one_right zero_le ha₂)))
        (by rw [map_mul]; exact ((mul_le_of_le_one_right zero_le ha₃).trans ht_le_r).trans hr2.le)))
        (by rw [map_pow]; gcongr)))
        (by rw [map_mul, map_mul]; calc v C.r * v C.t * v W.a₁ ≤ v C.r * v C.r * 1 := by gcongr
            _ = v C.r ^ 2 := by rw [mul_one, sq]))
    have heq : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁) = v (C.r ^ 3) := by
      rw [show W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁ =
        (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁) + C.r ^ 3 by ring]
      exact v.map_add_eq_of_lt_right hrest
    rw [heq, map_pow] at h6; exact not_lt_of_ge h6 ((hr.trans hr2).trans hr3)
  have ht : v C.t ≤ 1 := by
    have h2t : v (2 * C.t) ≤ 1 := by
      rw [show 2 * C.t = (W.a₃ + C.r * W.a₁ + 2 * C.t) - W.a₃ - C.r * W.a₁ by ring]
      refine (v.map_sub _ _).trans (max_le ((v.map_sub _ _).trans (max_le h3 ha₃)) (by rw [map_mul]; exact mul_le_one₀ hr zero_le ha₁))
    rwa [map_mul, hv2, one_mul] at h2t
  obtain ⟨uR, huR⟩ := (val_le_one_iff_mem_range (R := R) (C.u : K)).mp hu.le
  obtain ⟨uR', huR'⟩ := (val_le_one_iff_mem_range (R := R) ((C.u⁻¹ : Kˣ) : K)).mp
    (by change v ((C.u⁻¹ : Kˣ) : K) ≤ 1; rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one])
  have hu_mul : uR * uR' = 1 := IsFractionRing.injective R K (by rw [map_mul, map_one, huR, huR', Units.mul_inv])
  obtain ⟨rR, hrR⟩ := (val_le_one_iff_mem_range (R := R) C.r).mp hr
  obtain ⟨sR, hsR⟩ := (val_le_one_iff_mem_range (R := R) C.s).mp hs
  obtain ⟨tR, htR⟩ := (val_le_one_iff_mem_range (R := R) C.t).mp ht
  let CR : VariableChange R := ⟨⟨uR, uR', hu_mul, mul_comm uR uR' ▸ hu_mul⟩, rR, sR, tR⟩
  have hmod_eq : integralModel R W' = CR • integralModel R W := by
    have h1 : (integralModel R W').map (algebraMap R K) = (CR • integralModel R W).map (algebraMap R K) := by
      rw [← map_variableChange, show CR.map (algebraMap R K) = C by ext <;> simp [CR, huR, hrR, hsR, htR]]
      change (integralModel R W').baseChange K = C • (integralModel R W).baseChange K
      rw [baseChange_integralModel_eq, baseChange_integralModel_eq, hW']
    ext <;> apply IsFractionRing.injective R K
    · exact congrArg a₁ h1
    · exact congrArg a₂ h1
    · exact congrArg a₃ h1
    · exact congrArg a₄ h1
    · exact congrArg a₆ h1
  have : (W.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp inferInstance
  have hcard : Nat.card (W'.reduction R).toAffine.Point = Nat.card (W.reduction R).toAffine.Point := by
    rw [show W'.reduction R = (CR.map (residue R)) • W.reduction R by unfold reduction; rw [hmod_eq, ← map_variableChange]]
    exact vc_point_card_eq (W.reduction R).toAffine (CR.map (residue R))
  unfold localPolynomial; dsimp only; rw [if_pos hgood', hcard]

end DVR

lemma padic_dvd_intCast_iff (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℤ) (k : ℕ) :
    let p : ℕ := ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)
    ((p : v.adicCompletionIntegers ℚ) ^ k ∣ (m : v.adicCompletionIntegers ℚ)) ↔ (p : ℤ) ^ k ∣ m := by
  intro p; have : Fact p.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let eR : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  exact ⟨fun ⟨y, hy⟩ ↦ (PadicInt.pow_p_dvd_int_iff k m).mp ⟨eR y, by simpa using congrArg eR hy⟩,
    fun h ↦ by obtain ⟨y, hy⟩ := (PadicInt.pow_p_dvd_int_iff k m).mpr h; exact ⟨eR.symm y, eR.injective (by simpa using hy)⟩⟩

lemma rat_val_lt_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (r : v.adicCompletionIntegers ℚ) :
    let p : ℕ := ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation (v.adicCompletion ℚ)
      (algebraMap _ _ r) < 1 ↔ (p : v.adicCompletionIntegers ℚ) ∣ r := by
  intro p; have : Fact p.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let eR : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  rw [HeightOneSpectrum.valuation_lt_one_iff_mem]
  have h1 : r ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ↔ eR r ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    simp only [mem_maximalIdeal, mem_nonunits_iff]
    exact ⟨fun h hu ↦ h (by simpa using hu.map eR.symm.toRingHom), fun h hu ↦ h (hu.map eR.toRingHom)⟩
  change r ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ↔ _
  rw [h1, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨eR.symm y, eR.injective (by simpa using hy)⟩, fun ⟨y, hy⟩ ↦ ⟨eR y, by simpa using congrArg eR hy⟩⟩

lemma card_point_map_equiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] (W : WeierstrassCurve F₁) (e : F₁ ≃+* F₂) :
    Nat.card W.toAffine.Point = Nat.card (W.map e.toRingHom).toAffine.Point := by
  have heq : ∀ x y : F₁, W.toAffine.Nonsingular x y ↔ (W.map e.toRingHom).toAffine.Nonsingular (e x) (e y) := fun x y ↦ by
    simp only [Affine.nonsingular_iff', Affine.equation_iff', WeierstrassCurve.map]
    constructor <;> rintro ⟨h0, h1 | h2⟩
    · exact ⟨by simpa using congrArg e h0, Or.inl (fun h ↦ h1 (e.injective (by simpa [map_ofNat] using h)))⟩
    · exact ⟨by simpa using congrArg e h0, Or.inr (fun h ↦ h2 (e.injective (by simpa [map_ofNat] using h)))⟩
    · exact ⟨e.injective (by simpa using h0), Or.inl (fun h ↦ h1 (by simpa [map_ofNat] using congrArg e h))⟩
    · exact ⟨e.injective (by simpa using h0), Or.inr (fun h ↦ h2 (by simpa [map_ofNat] using congrArg e h))⟩
  refine Nat.card_congr
    { toFun := fun | .zero => .zero | .some (x := x) (y := y) h => .some (x := e x) (y := e y) ((heq x y).mp h)
      invFun := fun | .zero => .zero | .some (x := x) (y := y) h => .some (x := e.symm x) (y := e.symm y) ((heq _ _).mpr (by simpa using h))
      left_inv := fun P ↦ by cases P <;> simp
      right_inv := fun Q ↦ by cases Q <;> simp }

lemma LFunction_prime_pow_good (W : WeierstrassCurve ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) (D : VariableChange ℚ) :
    let E := D • W.map (Int.castRingHom ℚ)
    let a : ℤ := (p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point
    E.LFunction 1 = 1 ∧ E.LFunction p = a ∧ ∀ k, E.LFunction (p ^ (k + 2)) = a * E.LFunction (p ^ (k + 1)) - p * E.LFunction (p ^ k) := by
  intro E a; have hp : p.Prime := Fact.out
  let p' : Nat.Primes := ⟨p, hp⟩
  set v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p'
  have hpv : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ p')
  set R := v.adicCompletionIntegers ℚ; set F := v.adicCompletion ℚ
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let W0 : WeierstrassCurve ℚ := W.map (Int.castRingHom ℚ)
  let WF : WeierstrassCurve F := W0.baseChange F
  have hW_lift : WF = (W.map (Int.castRingHom R)).baseChange F := by ext <;> simp [WF, W0, baseChange, WeierstrassCurve.map]
  have : IsIntegral R WF := ⟨⟨W.map (Int.castRingHom R), hW_lift⟩⟩
  have hval_int : ∀ m : ℤ, (IsDiscreteValuationRing.maximalIdeal R).valuation F (m : F) = 1 ↔ ¬ (p : ℤ) ∣ m := fun m ↦ by
    have hle := (HeightOneSpectrum.valuation_le_one (K := F) (IsDiscreteValuationRing.maximalIdeal R) (m : R)).lt_or_eq
    have hlt_iff : (IsDiscreteValuationRing.maximalIdeal R).valuation F (algebraMap R F (m : R)) < 1 ↔ (p : ℤ) ∣ m := by
      have h1 := rat_val_lt_one_iff v (m : R); have h2 := padic_dvd_intCast_iff v m 1
      dsimp only at h1 h2; rw [hpv] at h1; rw [hpv, pow_one, pow_one] at h2; exact h1.trans h2
    rw [show (m : F) = algebraMap R F (m : R) by rw [map_intCast]]
    exact ⟨fun h1 hd ↦ (ne_of_lt (hlt_iff.mpr hd)) h1, fun hnd ↦ hle.resolve_left (mt hlt_iff.mp hnd)⟩
  have hΔF : (IsDiscreteValuationRing.maximalIdeal R).valuation F WF.Δ = 1 := by
    rw [show WF.Δ = (W.Δ : F) by change ((W.map (Int.castRingHom ℚ)).map (algebraMap ℚ F)).Δ = _; rw [map_Δ, map_Δ]; simp]
    exact (hval_int W.Δ).mpr hΔ
  have : WF.IsElliptic := WF.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ zero_ne_one (by rwa [h0, _root_.map_zero] at hΔF))
  have : IsMinimal R WF := isMinimal_of_val_Δ_eq_one WF hΔF
  have : WF.HasGoodReduction R := ⟨hΔF⟩
  have hv2 : (IsDiscreteValuationRing.maximalIdeal R).valuation F 2 = 1 := by
    rw [show (2 : F) = ((2 : ℤ) : F) by norm_num]
    exact (hval_int 2).mpr fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast hd))
  have hlp := localPolynomial_of_good_odd WF hv2 (D.baseChange F)
  rw [show D.baseChange F • WF = (D • W0).baseChange F from map_variableChange W0 D (algebraMap ℚ F)] at hlp
  have hcard : Nat.card (WF.reduction R).toAffine.Point = Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point := by
    let eκ : ResidueField R ≃+* ZMod p :=
      ((ResidueField.mapEquiv (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
        PadicInt.residueField).trans (ZMod.ringEquivCongr hpv)
    have hmod : integralModel R WF = W.map (Int.castRingHom R) := by
      have h1 : (integralModel R WF).map (algebraMap R F) = (W.map (Int.castRingHom R)).map (algebraMap R F) := by
        change (integralModel R WF).baseChange F = (W.map (Int.castRingHom R)).baseChange F
        rw [baseChange_integralModel_eq, hW_lift]
      refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;> apply IsFractionRing.injective R F
      · exact congrArg a₁ h1
      · exact congrArg a₂ h1
      · exact congrArg a₃ h1
      · exact congrArg a₄ h1
      · exact congrArg a₆ h1
    rw [card_point_map_equiv (WF.reduction R) eκ,
      show (WF.reduction R).map eκ.toRingHom = W.map (Int.castRingHom (ZMod p)) by
        unfold reduction; rw [hmod, WeierstrassCurve.map_map, WeierstrassCurve.map_map]; ext <;> simp [WeierstrassCurve.map]]
  rw [card_residueField_rat v, hpv, hcard] at hlp
  have hrec := coeff_of_quadratic_mul_eq_one a p ((E.baseChange F).localPowerSeries R)
    (by rw [← hlp]; exact PowerSeries.mul_invOfUnit _ 1 (by rw [hlp]; simp))
  have hL : ∀ k, E.LFunction (p ^ k) = PowerSeries.coeff k ((E.baseChange F).localPowerSeries R) := LFunction_prime_pow E p'
  exact ⟨by simpa using (hL 0).trans hrec.1, by simpa using (hL 1).trans hrec.2.1, fun k ↦ by rw [hL, hL, hL]; exact hrec.2.2 k⟩

lemma LFunction_prime_pow_additive (a : ℤ) {p : ℕ} (hp : p.Prime)
    (hΔp : (p : ℤ) ∣ (-64 * a ^ 3)) (hc4p : (p : ℤ) ∣ (-48 * a))
    (hmin : (¬ (p : ℤ) ^ 4 ∣ (-48 * a)) ∨ (¬ (p : ℤ) ^ 12 ∣ (-64 * a ^ 3)) ∨ (p = 2 ∧ a % 8 = 4))
    (D : VariableChange ℚ) (j : ℕ) :
    (D • (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ)).LFunction (p ^ (j + 1)) = 0 := by
  let p' : Nat.Primes := ⟨p, hp⟩
  set v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p'
  have hpv : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ p')
  set R := v.adicCompletionIntegers ℚ; set F := v.adicCompletion ℚ
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have hlt_v : ∀ r : R, (IsDiscreteValuationRing.maximalIdeal R).valuation F (algebraMap R F r) < 1 ↔ (p : R) ∣ r := fun r ↦ by
    have h := rat_val_lt_one_iff v r; dsimp only at h; rwa [hpv] at h
  have hdvd_v : ∀ (m : ℤ) (k : ℕ), ((p : R) ^ k ∣ (m : R)) ↔ (p : ℤ) ^ k ∣ m := fun m k ↦ by
    have h := padic_dvd_intCast_iff v m k; dsimp only at h; rwa [hpv] at h
  let W0 : WeierstrassCurve ℚ := ⟨0, 0, 0, (a : ℚ), 0⟩
  let WF : WeierstrassCurve F := W0.baseChange F
  have ha0 : a ≠ 0 := by rintro rfl; rcases hmin with h | h | ⟨_, h⟩ <;> simp at h
  have hW_lift : WF = (⟨0, 0, 0, (a : R), 0⟩ : WeierstrassCurve R).baseChange F := by ext <;> simp [WF, W0, baseChange, WeierstrassCurve.map]
  have : IsIntegral R WF := ⟨⟨⟨0, 0, 0, (a : R), 0⟩, hW_lift⟩⟩
  have hWFZ : WF = (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map (Int.castRingHom F) := by ext <;> simp [WF, W0, baseChange, WeierstrassCurve.map]
  have hΔ_eq : WF.Δ = ((-64 * a ^ 3 : ℤ) : F) := by rw [hWFZ, map_Δ]; exact congrArg Int.cast (by simp [Δ, b₂, b₄, b₆, b₈]; ring)
  have hc4_eq : WF.c₄ = ((-48 * a : ℤ) : F) := by rw [hWFZ, map_c₄]; exact congrArg Int.cast (by simp [c₄, b₂, b₄]; ring)
  have : WF.IsElliptic := WF.isElliptic_iff.mpr (by rw [hΔ_eq, isUnit_iff_ne_zero]; exact Int.cast_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 3 ha0)))
  have hminW : IsMinimal R WF := by
    refine ⟨⟨by simpa using ‹IsIntegral R WF›, fun C _ _ ↦ ?_⟩⟩
    change valuation_Δ_aux R (C • WF) ≤ valuation_Δ_aux R (1 • WF)
    rw [one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral R (C • WF),
      valuation_Δ_aux_eq_of_isIntegral R WF, variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀]
    by_contra hlt; push Not at hlt
    have hu_lt : (IsDiscreteValuationRing.maximalIdeal R).valuation F (C.u : F) < 1 := by
      by_contra hu; push Not at hu
      exact not_le_of_gt hlt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hu)))
    obtain ⟨uR, huR⟩ := (val_le_one_iff_mem_range (R := R) (C.u : F)).mp hu_lt.le
    have hpu : (p : R) ∣ uR := (hlt_v uR).mp (huR.symm ▸ hu_lt)
    set CW := integralModel R (C • WF)
    have hdiv_c4 : (p : R) ^ 4 ∣ ((-48 * a : ℤ) : R) := (pow_dvd_pow_of_dvd hpu 4).trans ⟨CW.c₄, (IsFractionRing.injective R F <| by
      rw [map_mul, map_pow, huR, integralModel_c₄_eq R (C • WF), variableChange_c₄, hc4_eq, Units.val_inv_eq_inv_val,
        inv_pow, mul_inv_cancel_left₀ (pow_ne_zero 4 C.u.ne_zero), map_intCast]).symm⟩
    have hdiv_Δ : (p : R) ^ 12 ∣ ((-64 * a ^ 3 : ℤ) : R) := (pow_dvd_pow_of_dvd hpu 12).trans ⟨CW.Δ, (IsFractionRing.injective R F <| by
      rw [map_mul, map_pow, huR, integralModel_Δ_eq R (C • WF), variableChange_Δ, hΔ_eq, Units.val_inv_eq_inv_val,
        inv_pow, mul_inv_cancel_left₀ (pow_ne_zero 12 C.u.ne_zero), map_intCast]).symm⟩
    rcases hmin with h | h | ⟨rfl, ha8⟩
    · exact h ((hdvd_v _ 4).mp hdiv_c4)
    · exact h ((hdvd_v _ 12).mp hdiv_Δ)
    · obtain ⟨u0, hu0⟩ := hpu
      have hWF0 : WF.a₁ = 0 ∧ WF.a₂ = 0 ∧ WF.a₃ = 0 ∧ WF.a₄ = (a : F) ∧ WF.a₆ = 0 := by simp [WF, W0, baseChange, WeierstrassCurve.map]
      have hsR : algebraMap R F (u0 * CW.a₁) = C.s := by
        have h := integralModel_a₁_eq R (C • WF); rw [variableChange_a₁, hWF0.1, zero_add, Units.val_inv_eq_inv_val] at h
        have h2s : (2 : F) * C.s = (C.u : F) * algebraMap R F CW.a₁ := by rw [h, mul_inv_cancel_left₀ C.u.ne_zero]
        rw [← huR, hu0, map_mul, Nat.cast_ofNat] at h2s
        exact mul_left_cancel₀ (by norm_num : (2 : F) ≠ 0) (by rw [h2s]; simp only [map_mul, map_ofNat]; ring)
      set sR := u0 * CW.a₁
      have h3r : (3 : F) * C.r - C.s ^ 2 = (C.u : F) ^ 2 * algebraMap R F CW.a₂ := by
        have h := integralModel_a₂_eq R (C • WF); rw [variableChange_a₂, hWF0.1, hWF0.2.1, Units.val_inv_eq_inv_val] at h
        rw [h, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero 2 C.u.ne_zero)]; ring
      have h3_unit : IsUnit (3 : R) := notMem_maximalIdeal.mp fun hmem ↦ by
        have : (2 : ℤ) ^ 1 ∣ 3 := (hdvd_v 3 1).mp (by simpa using (hlt_v 3).mp ((HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) _ _).mpr hmem))
        omega
      let rR : R := h3_unit.unit⁻¹ * (sR ^ 2 + uR ^ 2 * CW.a₂)
      have hrR : algebraMap R F rR = C.r := mul_left_cancel₀ (by norm_num : (3 : F) ≠ 0) (by
        have h3eq : algebraMap R F (3 * rR) = algebraMap R F (sR ^ 2 + uR ^ 2 * CW.a₂) := by
          congr 1; dsimp [rR]; rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
        rw [map_mul, map_ofNat] at h3eq; rw [h3eq, map_add, map_pow, hsR, map_mul, map_pow, huR]; linear_combination -h3r)
      have hr_mod : 3 * rR - sR ^ 2 = 4 * (u0 ^ 2 * CW.a₂) := IsFractionRing.injective R F <| by
        simp only [map_sub, map_mul, map_pow, map_ofNat, hrR, hsR, h3r, ← huR, hu0, Nat.cast_ofNat]; ring
      have ht0 : algebraMap R F (4 * (u0 ^ 3 * CW.a₃)) = C.t := by
        have h := integralModel_a₃_eq R (C • WF); rw [variableChange_a₃, hWF0.1, hWF0.2.2.1, Units.val_inv_eq_inv_val] at h
        have h2t : (2 : F) * C.t = (C.u : F) ^ 3 * algebraMap R F CW.a₃ := by rw [h, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero 3 C.u.ne_zero)]; ring
        rw [← huR, hu0, map_mul, Nat.cast_ofNat] at h2t
        exact mul_left_cancel₀ (by norm_num : (2 : F) ≠ 0) (by rw [h2t]; simp only [map_mul, map_pow, map_ofNat]; ring)
      set t0 := u0 ^ 3 * CW.a₃
      have h4_eq : (a : R) + 3 * rR ^ 2 - 2 * sR * (4 * t0) = uR ^ 4 * CW.a₄ := IsFractionRing.injective R F <| by
        have h := integralModel_a₄_eq R (C • WF); rw [variableChange_a₄, hWF0.1, hWF0.2.1, hWF0.2.2.1, hWF0.2.2.2.1, Units.val_inv_eq_inv_val] at h
        have ha4' : (a : F) + 3 * C.r ^ 2 - 2 * C.s * C.t = (C.u : F) ^ 4 * algebraMap R F CW.a₄ := by
          rw [h, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero 4 C.u.ne_zero)]; ring
        simp only [map_sub, map_add, map_mul, map_pow, map_intCast, map_ofNat, hrR, hsR, huR]
        rw [show (4 : F) * algebraMap R F t0 = C.t by rw [← map_ofNat (algebraMap R F) 4, ← map_mul, ht0]]; exact ha4'
      have h8dvd : 8 ∣ ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) ^ 3 := by rw [hpv]; norm_num
      let φ8 : R →+* ZMod 8 := (ZMod.castHom h8dvd (ZMod 8)).comp
        ((PadicInt.toZModPow 3).comp (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingHom)
      have hφ4 : φ8 (a : R) = 4 := by
        rw [show φ8 (a : R) = (a : ZMod 8) by simp [φ8], show (a : ZMod 8) = ((a % 8 : ℤ) : ZMod 8) by
          conv_lhs => rw [← Int.emod_add_mul_ediv a 8]
          push_cast; rw [show (8 : ZMod 8) = 0 from rfl, zero_mul, add_zero], ha8]; norm_num
      have hφ_r : 3 * φ8 rR = φ8 sR ^ 2 + 4 * φ8 (u0 ^ 2 * CW.a₂) := by
        have := congrArg φ8 hr_mod; simp only [map_sub, map_mul, map_pow, map_ofNat] at this ⊢; linear_combination this
      have hφ_a4 : 4 + 3 * φ8 rR ^ 2 = 0 := by
        have := congrArg φ8 h4_eq
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hu0, Nat.cast_ofNat, hφ4] at this
        have hmul0 : (2 : ZMod 8) * φ8 sR * (4 * φ8 t0) = 0 := by
          rw [show (2 : ZMod 8) * φ8 sR * (4 * φ8 t0) = 8 * (φ8 sR * φ8 t0) by ring, show (8 : ZMod 8) = 0 from rfl, zero_mul]
        rw [hmul0, sub_zero, mul_pow, show (2 : ZMod 8) ^ 4 = 0 by decide, zero_mul, zero_mul] at this; exact this
      exact (by decide : ∀ (x y z : ZMod 8), 3 * x = y ^ 2 + 4 * z → 4 + 3 * x ^ 2 ≠ 0) (φ8 rR) (φ8 sR) (φ8 (u0 ^ 2 * CW.a₂)) hφ_r hφ_a4
  have hadd : WF.HasAdditiveReduction R := ⟨
    by rw [hΔ_eq, ← map_intCast (algebraMap R F)]; exact (hlt_v _).mpr (by simpa only [pow_one] using (hdvd_v (-64 * a ^ 3) 1).mpr (by simpa only [pow_one] using hΔp)),
    by rw [hc4_eq, ← map_intCast (algebraMap R F)]; exact (hlt_v _).mpr (by simpa only [pow_one] using (hdvd_v (-48 * a) 1).mpr (by simpa only [pow_one] using hc4p))⟩
  have hlp : ((D • W0).baseChange F).localPolynomial R = 1 := by
    rw [show (D • W0).baseChange F = D.baseChange F • WF from (map_variableChange W0 D (algebraMap ℚ F)).symm]
    exact localPolynomial_eq_one_of_additive WF (D.baseChange F)
  have hps : ((D • W0).baseChange F).localPowerSeries R = 1 := by
    unfold localPowerSeries; rw [hlp, coe_one]; simpa using PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  have heq : @baseChange ℚ _ (D • W0) F _ (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v) = (D • W0).baseChange F := by
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;> exact RingHom.congr_fun (Subsingleton.elim _ _) _
  rw [LFunction_prime_pow (D • W0) p' (j + 1)]
  change PowerSeries.coeff (j + 1) ((@baseChange ℚ _ (D • W0) F _ (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v)).localPowerSeries R) = 0
  rw [heq, hps, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j)]

end LocalEuler

section CMHecke
open Finset

def isPrimary (z : GaussianInt) : Prop := z.re % 4 = 1 ∧ z.im % 2 = 0
instance : DecidablePred isPrimary := fun z ↦ by unfold isPrimary; infer_instance
lemma isPrimary_one : isPrimary 1 := by simp [isPrimary]
lemma isPrimary_star {z : GaussianInt} (hz : isPrimary z) : isPrimary (star z) := ⟨hz.1, by have := hz.2; simp; omega⟩

lemma isPrimary_mul {z w : GaussianInt} (hz : isPrimary z) (hw : isPrimary w) : isPrimary (z * w) := by
  rcases hz with ⟨hz1, hz2⟩; rcases hw with ⟨hw1, hw2⟩
  refine ⟨?_, by change (z.re * w.im + z.im * w.re) % 2 = 0; rw [Int.add_emod, Int.mul_emod z.re, Int.mul_emod z.im, hz2, hw2]; norm_num⟩
  change (z.re * w.re + (-1) * z.im * w.im) % 4 = 1
  obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hz2; obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero hw2
  have hr : (z.re * w.re) % 4 = 1 := by rw [Int.mul_emod, hz1, hw1]; norm_num
  rw [ha, hb, show z.re * w.re + -1 * (2 * a) * (2 * b) = z.re * w.re - 4 * (a * b) by ring]; omega

lemma norm_eq_sq_add_sq (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by simp [Zsqrtd.norm_def]; ring
lemma norm_nonneg (z : GaussianInt) : 0 ≤ z.norm := by rw [norm_eq_sq_add_sq]; positivity
lemma norm_pow_eq (z : GaussianInt) (k : ℕ) : (z ^ k).norm = z.norm ^ k := map_pow Zsqrtd.normMonoidHom z k

lemma norm_mod_four_of_isPrimary {z : GaussianInt} (hz : isPrimary z) : z.norm % 4 = 1 := by
  rw [norm_eq_sq_add_sq]
  obtain ⟨a, ha⟩ : ∃ a, z.re = 4 * a + 1 := ⟨z.re / 4, by have := hz.1; omega⟩
  obtain ⟨b, hb⟩ : ∃ b, z.im = 2 * b := ⟨z.im / 2, by have := hz.2; omega⟩
  rw [ha, hb]; ring_nf; omega

lemma unit_cases {u : GaussianInt} (hu : u.norm = 1) : u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  rw [norm_eq_sq_add_sq] at hu
  have h1 : u.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.im]
  have h2 : u.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.re]
  have hr : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by have : -1 ≤ u.re := (by nlinarith); have : u.re ≤ 1 := (by nlinarith); omega
  have hi : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by have : -1 ≤ u.im := (by nlinarith); have : u.im ≤ 1 := (by nlinarith); omega
  rcases hr with hr | hr | hr <;> rcases hi with hi | hi | hi <;> simp_all [GaussianInt, Zsqrtd.ext_iff]

lemma unit_eq_one_of_isPrimary {u z : GaussianInt} (hu : u.norm = 1) (hz : isPrimary z) (huz : isPrimary (u * z)) : u = 1 := by
  rcases unit_cases hu with rfl | rfl | rfl | rfl
  · rfl
  · exfalso; have := hz.1; have h2 := huz.1; simp at h2; omega
  · exfalso; have := hz.2; have h2 := huz.1; simp at h2; omega
  · exfalso; have := hz.2; have h2 := huz.1; simp at h2; omega

lemma exists_primary_unit {z : GaussianInt} (hodd : z.norm % 2 = 1) : ∃ u : GaussianInt, u.norm = 1 ∧ isPrimary (u * z) := by
  rw [norm_eq_sq_add_sq] at hodd
  have hpar : (z.re % 2 = 1 ∧ z.im % 2 = 0) ∨ (z.re % 2 = 0 ∧ z.im % 2 = 1) := by
    have hs1 : z.re ^ 2 % 2 = z.re % 2 := by rw [sq, Int.mul_emod]; rcases Int.emod_two_eq_zero_or_one z.re with h | h <;> simp [h]
    have hs2 : z.im ^ 2 % 2 = z.im % 2 := by rw [sq, Int.mul_emod]; rcases Int.emod_two_eq_zero_or_one z.im with h | h <;> simp [h]
    omega
  rcases hpar with ⟨hr, hi⟩ | ⟨hr, hi⟩
  · by_cases h4 : z.re % 4 = 1
    · exact ⟨1, by simp [norm_eq_sq_add_sq], by rw [one_mul]; exact ⟨h4, hi⟩⟩
    · refine ⟨-1, by simp [norm_eq_sq_add_sq], ?_, ?_⟩ <;> simp <;> omega
  · by_cases h4 : z.im % 4 = 1
    · refine ⟨⟨0, -1⟩, by simp [norm_eq_sq_add_sq], ?_, ?_⟩ <;> simp <;> omega
    · refine ⟨⟨0, 1⟩, by simp [norm_eq_sq_add_sq], ?_, ?_⟩ <;> simp <;> omega

def primSet (n : ℕ) : Finset GaussianInt :=
  ((Icc (-(n : ℤ)) (n : ℤ) ×ˢ Icc (-(n : ℤ)) (n : ℤ)).image (fun p ↦ (⟨p.1, p.2⟩ : GaussianInt))).filter
    (fun z ↦ z.norm = (n : ℤ) ∧ isPrimary z)

lemma mem_primSet {n : ℕ} {z : GaussianInt} : z ∈ primSet n ↔ z.norm = (n : ℤ) ∧ isPrimary z := by
  simp only [primSet, mem_filter, mem_image, mem_product, mem_Icc]
  refine ⟨fun h ↦ h.2, fun ⟨hn, hp⟩ ↦ ⟨⟨(z.re, z.im), ⟨?_, ?_⟩, rfl⟩, hn, hp⟩⟩
  · have : z.re ^ 2 ≤ (n : ℤ) := by rw [← hn, norm_eq_sq_add_sq]; linarith [sq_nonneg z.im]
    exact abs_le.mp (by nlinarith [sq_abs z.re, abs_nonneg z.re])
  · have : z.im ^ 2 ≤ (n : ℤ) := by rw [← hn, norm_eq_sq_add_sq]; linarith [sq_nonneg z.re]
    exact abs_le.mp (by nlinarith [sq_abs z.im, abs_nonneg z.im])

def cmCoeff (n : ℕ) : ℤ := ∑ z ∈ primSet n, z.re

lemma sum_re_eq {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical induction s using Finset.induction_on with | empty => simp | insert a s ha ih => simp [sum_insert ha, ih]

lemma sum_im_eq {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) : (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical induction s using Finset.induction_on with | empty => simp | insert a s ha ih => simp [sum_insert ha, ih]

lemma coe_cmCoeff (n : ℕ) : ((cmCoeff n : ℤ) : GaussianInt) = ∑ z ∈ primSet n, z := by
  have him : ∑ z ∈ primSet n, z.im = 0 := by
    have hstar : ∑ z ∈ primSet n, (star z).im = ∑ z ∈ primSet n, z.im :=
      sum_bij (fun z _ ↦ star z)
        (fun z hz ↦ mem_primSet.mpr ⟨by simp [(mem_primSet.mp hz).1], isPrimary_star (mem_primSet.mp hz).2⟩)
        (fun _ _ _ _ h ↦ star_injective h)
        (fun z hz ↦ ⟨star z, mem_primSet.mpr ⟨by simp [(mem_primSet.mp hz).1], isPrimary_star (mem_primSet.mp hz).2⟩, star_star z⟩)
        (fun _ _ ↦ rfl)
    have hneg : ∑ z ∈ primSet n, (star z).im = -(∑ z ∈ primSet n, z.im) := by rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ rfl
    linarith
  exact Zsqrtd.ext (by rw [sum_re_eq]; rfl) (by rw [sum_im_eq, him]; rfl)

lemma cmCoeff_eq_zero_of_mod_four_ne_one {n : ℕ} (hn : n % 4 ≠ 1) : cmCoeff n = 0 := by
  have hempty : primSet n = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
    obtain ⟨h1, h2⟩ := mem_primSet.mp hz; have := norm_mod_four_of_isPrimary h2; rw [h1] at this; omega
  simp [cmCoeff, hempty]

lemma cmCoeff_zero : cmCoeff 0 = 0 := cmCoeff_eq_zero_of_mod_four_ne_one (by decide)

lemma cmCoeff_one : cmCoeff 1 = 1 := by
  have h1 : primSet 1 = {1} := by
    ext z; simp only [mem_primSet, mem_singleton]
    exact ⟨fun ⟨hn, hp⟩ ↦ by simpa using unit_eq_one_of_isPrimary hn isPrimary_one (by simpa using hp),
      fun h ↦ by subst h; exact ⟨by simp [norm_eq_sq_add_sq], isPrimary_one⟩⟩
  simp [cmCoeff, h1]

lemma cmCoeff_mul_of_coprime {m n : ℕ} (hmn : Nat.Coprime m n) : cmCoeff (m * n) = cmCoeff m * cmCoeff n := by
  by_cases hm : m = 0; · subst hm; simp [cmCoeff_zero]
  by_cases hn : n = 0; · subst hn; simp [cmCoeff_zero]
  have hbij : ∑ z ∈ primSet (m * n), z = ∑ p ∈ primSet m ×ˢ primSet n, p.1 * p.2 := by
    symm; refine sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨z, w⟩ hp; obtain ⟨hz, hw⟩ := mem_product.mp hp
      obtain ⟨hzn, hzp⟩ := mem_primSet.mp hz; obtain ⟨hwn, hwp⟩ := mem_primSet.mp hw
      exact mem_primSet.mpr ⟨by rw [Zsqrtd.norm_mul, hzn, hwn]; push_cast; rfl, isPrimary_mul hzp hwp⟩
    · rintro ⟨z₁, w₁⟩ hp₁ ⟨z₂, w₂⟩ hp₂ heq; dsimp only at heq
      obtain ⟨hz₁, hw₁⟩ := mem_product.mp hp₁; obtain ⟨hz₂, hw₂⟩ := mem_product.mp hp₂
      obtain ⟨hzn₁, hzp₁⟩ := mem_primSet.mp hz₁; obtain ⟨hwn₁, hwp₁⟩ := mem_primSet.mp hw₁
      obtain ⟨hzn₂, hzp₂⟩ := mem_primSet.mp hz₂; obtain ⟨hwn₂, hwp₂⟩ := mem_primSet.mp hw₂
      have hcop : IsCoprime z₁ w₂ := by
        have hbez : (Nat.gcdA m n : ℤ) * m + (Nat.gcdB m n : ℤ) * n = 1 := by
          have := Nat.gcd_eq_gcd_ab m n; rw [hmn.gcd_eq_one] at this; push_cast at this; linarith
        refine ⟨(Nat.gcdA m n : GaussianInt) * star z₁, (Nat.gcdB m n : GaussianInt) * star w₂, ?_⟩
        have hz1m : z₁ * star z₁ = (m : GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj, hzn₁]; simp
        have hw2n : w₂ * star w₂ = (n : GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj, hwn₂]; simp
        have : (Nat.gcdA m n : GaussianInt) * star z₁ * z₁ + (Nat.gcdB m n : GaussianInt) * star w₂ * w₂ =
            (((Nat.gcdA m n : ℤ) * m + (Nat.gcdB m n : ℤ) * n : ℤ) : GaussianInt) := by
          rw [show (Nat.gcdA m n : GaussianInt) * star z₁ * z₁ + (Nat.gcdB m n : GaussianInt) * star w₂ * w₂ =
            (Nat.gcdA m n : GaussianInt) * (z₁ * star z₁) + (Nat.gcdB m n : GaussianInt) * (w₂ * star w₂) by ring, hz1m, hw2n]; push_cast; ring
        rw [this, hbez]; simp
      obtain ⟨u, hu⟩ : z₁ ∣ z₂ := hcop.dvd_of_dvd_mul_right ⟨w₁, heq.symm⟩
      have hun : u.norm = 1 := by
        have h := congrArg Zsqrtd.norm hu; rw [Zsqrtd.norm_mul, hzn₁, hzn₂] at h
        exact mul_left_cancel₀ (by exact_mod_cast hm : (m : ℤ) ≠ 0) (by linarith)
      have hz_eq : z₁ = z₂ := by rw [hu, unit_eq_one_of_isPrimary hun hzp₁ (by rw [mul_comm, ← hu]; exact hzp₂), mul_one]
      have hz1_ne : z₁ ≠ 0 := fun h0 ↦ by rw [h0, Zsqrtd.norm_zero] at hzn₁; exact hm (by exact_mod_cast hzn₁.symm)
      exact Prod.ext hz_eq (mul_left_cancel₀ hz1_ne (by rw [heq, hz_eq]))
    · intro x hx; obtain ⟨hxn, hxp⟩ := mem_primSet.mp hx
      have hmn_2 : (m * n) % 2 = 1 := by have := norm_mod_four_of_isPrimary hxp; rw [hxn] at this; omega
      have hm_odd : m % 2 = 1 := by rw [Nat.mul_mod] at hmn_2; rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] at hmn_2 ⊢
      have hn_odd : n % 2 = 1 := by rw [Nat.mul_mod] at hmn_2; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] at hmn_2 ⊢
      let g : GaussianInt := EuclideanDomain.gcd x (m : GaussianInt)
      obtain ⟨h, hh⟩ : g ∣ x := EuclideanDomain.gcd_dvd_left x (m : GaussianInt)
      obtain ⟨k, hk⟩ : g ∣ (m : GaussianInt) := EuclideanDomain.gcd_dvd_right x (m : GaussianInt)
      have hg0 : g ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hk; exact hm (by have := congrArg Zsqrtd.re hk; simp at this; omega)
      have hcop_hk : IsCoprime h k := by
        let a := EuclideanDomain.gcdA x (m : GaussianInt); let b := EuclideanDomain.gcdB x (m : GaussianInt)
        refine ⟨a, b, mul_left_cancel₀ hg0 ?_⟩
        rw [show g * (a * h + b * k) = g * h * a + g * k * b by ring, ← hh, ← hk, ← EuclideanDomain.gcd_eq_gcd_ab x (m : GaussianInt), mul_one]
      have hk_dvd : k ∣ star x := hcop_hk.symm.dvd_of_dvd_mul_left ⟨(n : GaussianInt), mul_left_cancel₀ hg0 (by
        rw [show g * (h * star x) = (g * h) * star x by ring, ← hh, ← Zsqrtd.norm_eq_mul_conj, hxn]
        rw [show (((m * n : ℕ) : ℤ) : GaussianInt) = (m : GaussianInt) * (n : GaussianInt) by push_cast; rfl, hk]; ring)⟩
      have hmnorm : ((m : GaussianInt)).norm = (m : ℤ) ^ 2 := by simp [norm_eq_sq_add_sq]
      have hprod_nat : g.norm.natAbs * k.norm.natAbs = m * m := by
        have := congrArg (fun t : GaussianInt ↦ t.norm.natAbs) hk
        rw [Zsqrtd.norm_mul, Int.natAbs_mul, hmnorm, sq, Int.natAbs_mul, Int.natAbs_natCast] at this; exact this.symm
      have hgcd : Nat.gcd (m * n) (m * m) = m := by rw [Nat.gcd_mul_left, hmn.symm.gcd_eq_one, mul_one]
      have hng_nat : g.norm.natAbs ∣ m := hgcd ▸ Nat.dvd_gcd
        ⟨h.norm.natAbs, by have := congrArg (fun t : GaussianInt ↦ t.norm.natAbs) hh; rwa [Zsqrtd.norm_mul, Int.natAbs_mul, hxn, Int.natAbs_natCast] at this⟩
        ⟨k.norm.natAbs, hprod_nat.symm⟩
      have hnk_nat : k.norm.natAbs ∣ m := hgcd ▸ Nat.dvd_gcd
        (by obtain ⟨q, hq⟩ := hk_dvd; exact ⟨q.norm.natAbs, by have := congrArg (fun t : GaussianInt ↦ t.norm.natAbs) hq; rwa [Zsqrtd.norm_mul, Int.natAbs_mul, Zsqrtd.norm_conj, hxn, Int.natAbs_natCast] at this⟩)
        ⟨g.norm.natAbs, by linarith⟩
      have hng_le : g.norm.natAbs ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hng_nat
      have hnk_le : k.norm.natAbs ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hnk_nat
      have hng_eq : g.norm = (m : ℤ) := by
        have hnat : g.norm.natAbs = m := by have hm0 : 0 < m := Nat.pos_of_ne_zero hm; zify at hng_le hnk_le hprod_nat hm0 ⊢; nlinarith [abs_nonneg g.norm, abs_nonneg k.norm]
        have := norm_nonneg g; omega
      have hnh_eq : h.norm = (n : ℤ) := by
        have := congrArg Zsqrtd.norm hh; rw [Zsqrtd.norm_mul, hng_eq, hxn, Nat.cast_mul] at this
        exact mul_left_cancel₀ (by exact_mod_cast hm : (m : ℤ) ≠ 0) this.symm
      obtain ⟨u, hun, hup⟩ := exists_primary_unit (z := g) (by rw [hng_eq]; omega)
      have hustar : u * star u = 1 := by rw [← Zsqrtd.norm_eq_mul_conj, hun]; simp
      let g' := u * g; let h' := star u * h
      have hmul' : g' * h' = x := by dsimp [g', h']; rw [show (u * g) * (star u * h) = (u * star u) * (g * h) by ring, hustar, one_mul, ← hh]
      have hg'n : g'.norm = (m : ℤ) := by rw [Zsqrtd.norm_mul, hun, one_mul, hng_eq]
      have hh'n : h'.norm = (n : ℤ) := by rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hun, one_mul, hnh_eq]
      obtain ⟨v, hvn, hvp⟩ := exists_primary_unit (z := h') (by rw [hh'n]; omega)
      have hv1 : v = 1 := unit_eq_one_of_isPrimary hvn hxp (by rw [show v * x = g' * (v * h') by rw [← hmul']; ring]; exact isPrimary_mul hup hvp)
      exact ⟨(g', h'), mem_product.mpr ⟨mem_primSet.mpr ⟨hg'n, hup⟩, mem_primSet.mpr ⟨hh'n, by rwa [hv1, one_mul] at hvp⟩⟩, hmul'⟩
  exact Int.cast_injective (α := GaussianInt) (by
    rw [coe_cmCoeff, hbij, sum_product, Int.cast_mul, coe_cmCoeff, coe_cmCoeff, sum_mul]
    exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm)

lemma cmCoeff_prime_pow_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) :
    ∀ k : ℕ, cmCoeff (p ^ (2 * k)) = (-(p : ℤ)) ^ k ∧ cmCoeff (p ^ (2 * k + 1)) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hneg1 : ¬ IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hprim : ∀ k : ℕ, primSet (p ^ (2 * k)) = {(((-(p : ℤ)) ^ k : ℤ) : GaussianInt)} := fun k ↦ by
    induction k with
    | zero =>
      ext z; simp only [pow_zero, mem_primSet, mem_singleton, Int.cast_one]
      exact ⟨fun ⟨hn, hpz⟩ ↦ by simpa using unit_eq_one_of_isPrimary hn isPrimary_one (by simpa using hpz),
        fun h ↦ by subst h; exact ⟨by simp [norm_eq_sq_add_sq], isPrimary_one⟩⟩
    | succ k ih =>
      ext z; simp only [mem_primSet, mem_singleton]; constructor
      · rintro ⟨hzn, hzp⟩
        have hp_dvd : (p : ℤ) ∣ z.re ^ 2 + z.im ^ 2 := by rw [← norm_eq_sq_add_sq, hzn]; exact ⟨(p : ℤ) ^ (2 * k + 1), by push_cast; ring⟩
        have hre_dvd : (p : ℤ) ∣ z.re := by
          by_contra hnd
          have h0 : (z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2 = 0 := by have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd; push_cast at this; exact this
          have hnz : (z.re : ZMod p) ≠ 0 := fun h ↦ hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
          refine hneg1 ⟨(z.im : ZMod p) * (z.re : ZMod p)⁻¹, ?_⟩
          rw [← sq, show ((z.im : ZMod p) * (z.re : ZMod p)⁻¹) ^ 2 = (z.im : ZMod p) ^ 2 * ((z.re : ZMod p) ^ 2)⁻¹ by ring,
            show (z.im : ZMod p) ^ 2 = -((z.re : ZMod p) ^ 2) from eq_neg_of_add_eq_zero_right h0, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hnz)]
        obtain ⟨a, ha⟩ := hre_dvd
        have him_dvd : (p : ℤ) ∣ z.im := (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow (n := 2)
          (by obtain ⟨c, hc⟩ := hp_dvd; exact ⟨c - p * a ^ 2, by rw [ha] at hc; linarith⟩)
        obtain ⟨b, hb⟩ := him_dvd; let w : GaussianInt := ⟨-a, -b⟩
        have hzw : z = ((-(p : ℤ) : ℤ) : GaussianInt) * w := Zsqrtd.ext (by simp [w, ha]) (by simp [w, hb])
        have hwn : w.norm = (p ^ (2 * k) : ℕ) := by
          have := congrArg Zsqrtd.norm hzw
          rw [Zsqrtd.norm_mul, hzn, show (((-(p : ℤ) : ℤ) : GaussianInt)).norm = (p : ℤ) ^ 2 by simp [norm_eq_sq_add_sq]] at this
          exact mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)) (by rw [← this]; push_cast; ring)
        have hwp : isPrimary w := by
          have h1 := hzp.1; have h2 := hzp.2; rw [ha] at h1; rw [hb] at h2
          refine ⟨?_, ?_⟩
          · change (-a) % 4 = 1; have : (p * a) % 4 = (3 * (a % 4)) % 4 := by rw [Int.mul_emod, show (p : ℤ) % 4 = 3 by omega]
            omega
          · change (-b) % 2 = 0; have : (p * b) % 2 = (1 * (b % 2)) % 2 := by rw [Int.mul_emod, show (p : ℤ) % 2 = 1 by omega]
            omega
        have hw_eq : w = (((-(p : ℤ)) ^ k : ℤ) : GaussianInt) := mem_singleton.mp (ih ▸ mem_primSet.mpr ⟨hwn, hwp⟩)
        rw [hzw, hw_eq]; push_cast; ring
      · rintro rfl
        have hmod4 : ∀ j : ℕ, (-(p : ℤ)) ^ j % 4 = 1 := fun j ↦ by
          induction j with | zero => norm_num | succ j ihj => rw [pow_succ, Int.mul_emod, ihj, show (-(p : ℤ)) % 4 = 1 by omega]; norm_num
        refine ⟨?_, by simp only [Zsqrtd.re_intCast]; exact hmod4 (k + 1), by simp only [Zsqrtd.im_intCast, Int.zero_emod]⟩
        rw [norm_eq_sq_add_sq]; simp only [Zsqrtd.re_intCast, Zsqrtd.im_intCast, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, neg_sq]; push_cast; rw [← pow_mul]
  intro k; refine ⟨by rw [cmCoeff, hprim k, sum_singleton, Zsqrtd.re_intCast], cmCoeff_eq_zero_of_mod_four_ne_one ?_⟩
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, show p ^ 2 % 4 = 1 by rw [sq, Nat.mul_mod, hp3], one_pow, hp3]; decide

lemma prime_of_norm_prime {π : GaussianInt} {p : ℕ} (hp : p.Prime) (hπn : π.norm = p) : Prime π := by
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  refine ⟨fun hu ↦ hp.ne_one (by have := (Zsqrtd.norm_eq_one_iff' (d := -1) (by omega) π).mpr hu; omega), fun x y hxy ↦ ?_⟩
  have hn := congrArg (fun t : GaussianInt ↦ t.norm.natAbs) hxy
  rw [Zsqrtd.norm_mul, Int.natAbs_mul, hπn, Int.natAbs_natCast] at hn
  rcases hp.eq_one_or_self_of_dvd x.norm.natAbs ⟨y.norm.natAbs, hn⟩ with hx1 | hxp
  · left; exact (Zsqrtd.norm_eq_one_iff' (d := -1) (by omega) x).mp (by have := norm_nonneg x; omega)
  · right; have : y.norm.natAbs = 1 := by have := hp.pos; nlinarith
    exact (Zsqrtd.norm_eq_one_iff' (d := -1) (by omega) y).mp (by have := norm_nonneg y; omega)

lemma cmCoeff_prime_pow_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    ∃ π : GaussianInt, π.norm = p ∧ isPrimary π ∧ cmCoeff p = 2 * π.re ∧
      (∀ k : ℕ, cmCoeff (p ^ (k + 2)) = cmCoeff p * cmCoeff (p ^ (k + 1)) - p * cmCoeff (p ^ k)) ∧
      (∀ k : ℕ, |cmCoeff (p ^ k)| ≤ (p ^ k : ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  let z0 : GaussianInt := ⟨a, b⟩
  have hz0n : z0.norm = p := by rw [norm_eq_sq_add_sq]; change (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ); exact_mod_cast hab
  obtain ⟨u, hun, hπp⟩ := exists_primary_unit (z := z0) (by rw [hz0n]; omega)
  let π : GaussianInt := u * z0
  have hπn : π.norm = p := by rw [Zsqrtd.norm_mul, hun, one_mul, hz0n]
  have hπ_prime : Prime π := prime_of_norm_prime hp hπn
  have hπ_star_ne : π ≠ star π := fun h ↦ by
    have him : π.im = 0 := by have := congrArg Zsqrtd.im h; change π.im = -π.im at this; linarith
    have hre2 : π.re ^ 2 = (p : ℤ) := by have := hπn; rw [norm_eq_sq_add_sq, him] at this; linarith
    have hsq : p = π.re.natAbs * π.re.natAbs := by
      have := congrArg Int.natAbs hre2; rw [sq, Int.natAbs_mul, Int.natAbs_natCast] at this; exact this.symm
    rcases hp.eq_one_or_self_of_dvd _ ⟨π.re.natAbs, hsq⟩ with h | h <;> rw [h] at hsq
    · exact hp.ne_one hsq
    · have := hp.one_lt; nlinarith
  have hcop : IsCoprime π (star π) := hπ_prime.coprime_iff_not_dvd.mpr fun ⟨v, hv⟩ ↦ by
    have hvn : v.norm = 1 := by
      have := congrArg Zsqrtd.norm hv; rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hπn] at this
      exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by linarith)
    rw [unit_eq_one_of_isPrimary hvn hπp (by rw [mul_comm, ← hv]; exact isPrimary_star hπp), mul_one] at hv
    exact hπ_star_ne hv.symm
  have hset : ∀ k : ℕ, primSet (p ^ k) = (range (k + 1)).image (fun j ↦ π ^ j * (star π) ^ (k - j)) := fun k ↦ by
    induction k with
    | zero =>
      ext z; simp only [pow_zero, mem_primSet, mem_image, mem_range, Nat.cast_one]
      exact ⟨fun ⟨hn, hpz⟩ ↦ ⟨0, by omega, by simpa using (unit_eq_one_of_isPrimary hn isPrimary_one (by simpa using hpz)).symm⟩,
        by rintro ⟨a, ha, rfl⟩; obtain rfl : a = 0 := (by omega); simp [norm_eq_sq_add_sq, isPrimary_one]⟩
    | succ k ih =>
      ext z; simp only [mem_primSet, mem_image, mem_range]; constructor
      · rintro ⟨hzn, hzp⟩
        have hstep : ∀ (q w : GaussianInt), q.norm = p → isPrimary q → z = q * w →
            ∃ j ∈ range (k + 1), π ^ j * (star π) ^ (k - j) = w := fun q w hqn hqp hzw ↦ by
          have hwn : w.norm = (p ^ k : ℕ) := by
            have := congrArg Zsqrtd.norm hzw; rw [Zsqrtd.norm_mul, hqn, hzn, Nat.cast_pow, pow_succ'] at this
            exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by push_cast; linarith)
          obtain ⟨v, hvn, hvp⟩ := exists_primary_unit (z := w) (by rw [hwn]; have : p ^ k % 2 = 1 := (by rw [Nat.pow_mod, show p % 2 = 1 by omega, one_pow]; rfl); omega)
          have hv1 : v = 1 := unit_eq_one_of_isPrimary hvn hzp (by rw [hzw, show v * (q * w) = q * (v * w) by ring]; exact isPrimary_mul hqp hvp)
          have hw_mem : w ∈ primSet (p ^ k) := mem_primSet.mpr ⟨hwn, by rwa [hv1, one_mul] at hvp⟩
          rw [ih, mem_image] at hw_mem; exact hw_mem
        have hdvd_prod : π ∣ z * star z := by
          rw [← Zsqrtd.norm_eq_mul_conj, hzn]
          have hp_eq : (p : GaussianInt) = π * star π := by rw [← Zsqrtd.norm_eq_mul_conj, hπn]; simp
          exact ⟨star π * (p : GaussianInt) ^ k, by push_cast; rw [pow_succ, hp_eq]; ring⟩
        rcases hπ_prime.dvd_or_dvd hdvd_prod with ⟨w, hw⟩ | ⟨w, hw⟩
        · obtain ⟨j, hj, rfl⟩ := hstep π w hπn hπp hw
          exact ⟨j + 1, by simp only [mem_range] at hj ⊢; omega, by rw [hw, Nat.succ_sub_succ, pow_succ]; ring⟩
        · have hzw : z = star π * star w := by rw [← star_star z, hw, star_mul, mul_comm]
          obtain ⟨j, hj, hj_eq⟩ := hstep (star π) (star w) (by simp [hπn]) (isPrimary_star hπp) hzw
          exact ⟨j, by simp only [mem_range] at hj ⊢; omega, by rw [hzw, ← hj_eq, Nat.succ_sub (Nat.lt_succ_iff.mp (mem_range.mp hj)), pow_succ]; ring⟩
      · rintro ⟨j, hj, rfl⟩
        have hpow : ∀ (x : GaussianInt) (m : ℕ), isPrimary x → isPrimary (x ^ m) := fun x m hx ↦ by
          induction m with | zero => exact isPrimary_one | succ m ihm => rw [pow_succ]; exact isPrimary_mul ihm hx
        exact ⟨by rw [Zsqrtd.norm_mul, norm_pow_eq, norm_pow_eq, Zsqrtd.norm_conj, hπn, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hj)]; push_cast; rfl,
          isPrimary_mul (hpow π j hπp) (hpow (star π) (k + 1 - j) (isPrimary_star hπp))⟩
  have hinj : ∀ k : ℕ, Set.InjOn (fun j ↦ π ^ j * (star π) ^ (k - j)) (range (k + 1)) := fun k i hi j hj hij ↦ by
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp (mem_coe.mp hi))
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp (mem_coe.mp hj))
    by_contra hne
    have hlt_case : ∀ a b : ℕ, a ≤ k → b ≤ k → a < b → π ^ a * (star π) ^ (k - a) ≠ π ^ b * (star π) ^ (k - b) := fun a b _ hb hlt heq ↦ by
      have hπ0 : π ≠ 0 := hπ_prime.ne_zero
      have hs0 : star π ≠ 0 := fun h ↦ hπ0 (by simpa using congrArg star h)
      have h1 : π ^ (b - a) = (star π) ^ (b - a) := mul_left_cancel₀ (pow_ne_zero a hπ0) <| mul_right_cancel₀ (pow_ne_zero (k - b) hs0) <| by
        rw [← pow_add, Nat.add_sub_of_le hlt.le, ← heq, mul_assoc, ← pow_add, show b - a + (k - b) = k - a by omega]
      exact (hπ_prime.coprime_iff_not_dvd.mp hcop) (hπ_prime.dvd_of_dvd_pow ⟨π ^ (b - a - 1), by rw [← h1, ← pow_succ', Nat.sub_add_cancel (by omega)]⟩)
    exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ hlt_case i j hi' hj' hlt hij) (fun hgt ↦ hlt_case j i hj' hi' hgt hij.symm)
  have hsum : ∀ k : ℕ, ((cmCoeff (p ^ k) : ℤ) : GaussianInt) = ∑ j ∈ range (k + 1), π ^ j * (star π) ^ (k - j) := fun k ↦ by
    rw [coe_cmCoeff, hset k, sum_image (hinj k)]
  have hcm_p : cmCoeff p = 2 * π.re := by
    have h := hsum 1; simp only [pow_one, sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, one_mul, mul_one, Nat.sub_zero, Nat.sub_self] at h
    simpa [two_mul] using congrArg Zsqrtd.re h
  have hrec : ∀ k : ℕ, cmCoeff (p ^ (k + 2)) = cmCoeff p * cmCoeff (p ^ (k + 1)) - p * cmCoeff (p ^ k) := fun k ↦ Int.cast_injective (α := GaussianInt) (by
    push_cast; rw [hsum (k + 2), hsum (k + 1), hsum k,
      show ((cmCoeff p : ℤ) : GaussianInt) = π + star π by rw [hcm_p]; apply Zsqrtd.ext <;> simp [two_mul],
      show (p : GaussianInt) = π * star π by rw [← Zsqrtd.norm_eq_mul_conj, hπn]; simp]
    have hA : π * ∑ j ∈ range (k + 2), π ^ j * (star π) ^ (k + 1 - j) = ∑ j ∈ range (k + 2), π ^ (j + 1) * (star π) ^ (k + 2 - (j + 1)) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by rw [Nat.succ_sub_succ, pow_succ']; ring
    have hB : star π * ∑ j ∈ range (k + 2), π ^ j * (star π) ^ (k + 1 - j) =
        (star π) ^ (k + 2) + π * star π * ∑ j ∈ range (k + 1), π ^ j * (star π) ^ (k - j) := by
      rw [sum_range_succ', mul_add, mul_sum, mul_sum]; simp only [pow_zero, one_mul, Nat.sub_zero, ← pow_succ']
      rw [add_comm]; congr 1; exact sum_congr rfl fun j _ ↦ by rw [Nat.succ_sub_succ, pow_succ']; ring
    have hC : ∑ j ∈ range (k + 3), π ^ j * (star π) ^ (k + 2 - j) =
        (star π) ^ (k + 2) + ∑ j ∈ range (k + 2), π ^ (j + 1) * (star π) ^ (k + 2 - (j + 1)) := by rw [sum_range_succ']; simp [add_comm]
    rw [add_mul, hA, hB, hC]; ring)
  have h5 : 5 ≤ p := by have := hp.two_le; omega
  have hk_le : ∀ k : ℕ, (k + 1) ^ 2 ≤ p ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ n ih =>
      have : (n + 2) ^ 2 ≤ 5 * (n + 1) ^ 2 := by zify; nlinarith [Nat.cast_nonneg (α := ℤ) n]
      calc (n + 1 + 1) ^ 2 ≤ 5 * (n + 1) ^ 2 := this
        _ ≤ 5 * p ^ n := Nat.mul_le_mul_left 5 ih
        _ ≤ p * p ^ n := Nat.mul_le_mul_right _ h5
        _ = p ^ (n + 1) := (pow_succ' p n).symm
  have hbound : ∀ k : ℕ, |cmCoeff (p ^ k)| ≤ (p ^ k : ℤ) := fun k ↦ by
    have h1 : |cmCoeff (p ^ k)| ≤ ∑ z ∈ primSet (p ^ k), |z.re| := abs_sum_le_sum_abs _ _
    have h2 : ∑ z ∈ primSet (p ^ k), |z.re| ≤ ∑ _z ∈ primSet (p ^ k), (Nat.sqrt (p ^ k) : ℤ) := sum_le_sum fun z hz ↦ by
      have hsq : z.re.natAbs ^ 2 ≤ p ^ k := by
        have : z.re ^ 2 ≤ ((p ^ k : ℕ) : ℤ) := by rw [← (mem_primSet.mp hz).1, norm_eq_sq_add_sq]; linarith [sq_nonneg z.im]
        exact_mod_cast (by simpa [Int.natAbs_sq] using this : (z.re.natAbs : ℤ) ^ 2 ≤ ((p ^ k : ℕ) : ℤ))
      simpa [Int.natCast_natAbs] using (by exact_mod_cast Nat.le_sqrt.mpr (by simpa [sq] using hsq) : (z.re.natAbs : ℤ) ≤ (Nat.sqrt (p ^ k) : ℤ))
    rw [hset k] at h1
    rw [sum_const, hset k, card_image_of_injOn (hinj k), card_range, nsmul_eq_mul] at h2
    have hsq_nat : ((k + 1) * Nat.sqrt (p ^ k)) ^ 2 ≤ (p ^ k) ^ 2 := by
      rw [mul_pow, sq (p ^ k)]; exact Nat.mul_le_mul (hk_le k) (by simpa [sq] using Nat.sqrt_le (p ^ k))
    have hnat : (k + 1) * Nat.sqrt (p ^ k) ≤ p ^ k := not_lt.mp fun h ↦ (Nat.pow_lt_pow_left h two_ne_zero).not_ge hsq_nat
    exact h1.trans (h2.trans (by simpa only [Nat.cast_mul, Nat.cast_pow] using Int.ofNat_le.mpr hnat))
  exact ⟨π, hπn, hπp, hcm_p, hrec, hbound⟩

lemma abs_cmCoeff_le (m : ℕ) : |cmCoeff m| ≤ (m : ℤ) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | m; · simp [cmCoeff_zero]
    rcases m with _ | m; · simp [cmCoeff_one]
    set n := m + 2; set p := n.minFac; have hp : p.Prime := Nat.minFac_prime (by omega)
    set k := n.factorization p; have hk : 0 < k := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
    set r := n / p ^ k; have hnr : n = p ^ k * r := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
    have hcop : Nat.Coprime (p ^ k) r := (Nat.coprime_ordCompl hp (by omega)).pow_left k
    have hpk_le : |cmCoeff (p ^ k)| ≤ (p ^ k : ℤ) := by
      by_cases hp2 : p = 2
      · rw [hp2, cmCoeff_eq_zero_of_mod_four_ne_one (by have : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'; omega)]; simp
      · rcases (show p % 4 = 1 ∨ p % 4 = 3 by have := hp.eq_two_or_odd; omega) with hp1 | hp3
        · exact (cmCoeff_prime_pow_mod_four_eq_one hp hp1).choose_spec.2.2.2.2 k
        · rcases Nat.even_or_odd k with ⟨j, hk_eq⟩ | ⟨j, hk_eq⟩
          · rw [hk_eq, ← two_mul, (cmCoeff_prime_pow_mod_four_eq_three hp hp3 j).1, abs_pow, abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ p)]
            exact_mod_cast Nat.pow_le_pow_right hp.pos (by omega : j ≤ 2 * j)
          · rw [hk_eq, (cmCoeff_prime_pow_mod_four_eq_three hp hp3 j).2, abs_zero]; positivity
    have hr_lt : r < n := by
      have : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'
      have : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hnr; omega
      nlinarith
    rw [hnr, cmCoeff_mul_of_coprime hcop, abs_mul]; push_cast
    exact mul_le_mul hpk_le (ih r hr_lt) (abs_nonneg _) (by positivity)

def chi8 (n : ℕ) : ℤ := if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1
lemma chi8_one : chi8 1 = 1 := by decide

lemma chi8_mul (a b : ℕ) : chi8 (a * b) = chi8 a * chi8 b := by
  unfold chi8; have ha := Nat.mod_lt a (by decide : 0 < 8); have hb := Nat.mod_lt b (by decide : 0 < 8)
  have h8 : (a * b) % 8 = ((a % 8) * (b % 8)) % 8 := Nat.mul_mod a b 8
  rw [show (a * b) % 2 = ((a % 8) * (b % 8)) % 2 by rw [← Nat.mod_mod_of_dvd (a * b) (by decide : 2 ∣ 8), h8]; omega,
    h8, show a % 2 = (a % 8) % 2 by omega, show b % 2 = (b % 8) % 2 by omega]
  generalize a % 8 = x at ha ⊢; generalize b % 8 = y at hb ⊢
  interval_cases x <;> interval_cases y <;> decide

lemma chi8_prime_eq_legendre {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : chi8 p = legendreSym p 2 := by
  rw [legendreSym.at_two hp2]; have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
  rw [show ((p : ℕ) : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) by
    conv_lhs => rw [← Nat.div_add_mod p 8]
    push_cast; rw [show (8 : ZMod 8) = 0 from rfl, zero_mul, zero_add]]
  unfold chi8; rcases (show p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 by omega) with h | h | h | h <;> simp [h, hodd]

lemma abs_chi8_le_one (n : ℕ) : |chi8 n| ≤ 1 := by unfold chi8; split_ifs <;> norm_num

def cmTw (n : ℕ) : ℤ := chi8 n * cmCoeff n
def twCoeff (D n m : ℕ) : ℤ := jacobiSym (n : ℤ) m * (if D = 1 then cmTw m else cmCoeff m)

lemma abs_twCoeff_le (D n m : ℕ) : |twCoeff D n m| ≤ (m : ℤ) := by
  unfold twCoeff cmTw
  have hj : |jacobiSym (n : ℤ) m| ≤ 1 := by rcases jacobiSym.trichotomy (n : ℤ) m with h | h | h <;> rw [h] <;> norm_num
  have hcm := abs_cmCoeff_le m; have hc8 := abs_chi8_le_one m
  split_ifs
  · rw [abs_mul, abs_mul]; exact (mul_le_mul hj (mul_le_mul hc8 hcm (abs_nonneg _) zero_le_one) (by positivity) zero_le_one).trans (by linarith)
  · rw [abs_mul]; exact (mul_le_mul hj hcm (abs_nonneg _) zero_le_one).trans (by linarith)

lemma twCoeff_zero (D n : ℕ) : twCoeff D n 0 = 0 := by simp [twCoeff, cmTw, cmCoeff_zero]
lemma twCoeff_one (D n : ℕ) : twCoeff D n 1 = 1 := by simp [twCoeff, cmTw, chi8_one, cmCoeff_one]

lemma twCoeff_mul_of_coprime (D n : ℕ) {a b : ℕ} (hab : Nat.Coprime a b) : twCoeff D n (a * b) = twCoeff D n a * twCoeff D n b := by
  by_cases ha : a = 0; · subst ha; simp [twCoeff_zero]
  by_cases hb : b = 0; · subst hb; simp [twCoeff_zero]
  unfold twCoeff cmTw; rw [jacobiSym.mul_right' (n : ℤ) ha hb, chi8_mul, cmCoeff_mul_of_coprime hab]; split_ifs <;> ring

lemma twCoeff_two_pow (D n j : ℕ) : twCoeff D n (2 ^ (j + 1)) = 0 := by
  have h0 : cmCoeff (2 ^ (j + 1)) = 0 := cmCoeff_eq_zero_of_mod_four_ne_one (by have : 2 ∣ 2 ^ (j + 1) := dvd_pow_self 2 (Nat.succ_ne_zero j); omega)
  simp [twCoeff, cmTw, h0]

lemma twCoeff_prime_pow_dvd (D n : ℕ) {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (j : ℕ) : twCoeff D n (p ^ (j + 1)) = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩; unfold twCoeff
  rw [jacobiSym.pow_right, (jacobiSym.eq_zero_iff_not_coprime (a := (n : ℤ)) (b := p)).mpr (fun hgcd ↦
    hp.not_dvd_one ((by simpa [Int.gcd_natCast_natCast] using hgcd : n.gcd p = 1) ▸ Nat.dvd_gcd hpn dvd_rfl)),
    zero_pow (Nat.succ_ne_zero j), zero_mul]

lemma twCoeff_prime_pow_rec (D n : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : ¬ p ∣ n) (k : ℕ) :
    twCoeff D n (p ^ (k + 2)) = twCoeff D n p * twCoeff D n (p ^ (k + 1)) - p * twCoeff D n (p ^ k) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hj_sq : jacobiSym (n : ℤ) p ^ 2 = 1 := by
    have hne : jacobiSym (n : ℤ) p ≠ 0 := by rw [ne_eq, jacobiSym.eq_zero_iff_not_coprime, not_not, Int.gcd_natCast_natCast]; exact (hp.coprime_iff_not_dvd.mpr hpn).symm
    rcases jacobiSym.trichotomy (n : ℤ) p with h | h | h <;> first | exact absurd h hne | simp [h]
  have hc8_sq : chi8 p ^ 2 = 1 := by unfold chi8; simp [show p % 2 = 1 by have := hp.eq_two_or_odd; omega]
  have hcm_rec : cmCoeff (p ^ (k + 2)) = cmCoeff p * cmCoeff (p ^ (k + 1)) - p * cmCoeff (p ^ k) := by
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by have := hp.eq_two_or_odd; omega) with hp1 | hp3
    · exact (cmCoeff_prime_pow_mod_four_eq_one hp hp1).choose_spec.2.2.2.1 k
    · rw [cmCoeff_eq_zero_of_mod_four_ne_one (show p % 4 ≠ 1 by omega), zero_mul, zero_sub]
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [← two_mul, show 2 * j + 2 = 2 * (j + 1) by omega,
          (cmCoeff_prime_pow_mod_four_eq_three hp hp3 (j + 1)).1, (cmCoeff_prime_pow_mod_four_eq_three hp hp3 j).1, pow_succ']; ring
      · rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega,
          (cmCoeff_prime_pow_mod_four_eq_three hp hp3 (j + 1)).2, (cmCoeff_prime_pow_mod_four_eq_three hp hp3 j).2, mul_zero, neg_zero]
  have hc8_pow : ∀ m : ℕ, chi8 (p ^ m) = chi8 p ^ m := fun m ↦ by induction m with | zero => simp [chi8_one] | succ m ih => rw [pow_succ, chi8_mul, ih, pow_succ]
  unfold twCoeff cmTw; simp only [jacobiSym.pow_right, hc8_pow]; split_ifs
  · rw [hcm_rec]; linear_combination -(p : ℤ) * jacobiSym (n : ℤ) p ^ k * chi8 p ^ k * cmCoeff (p ^ k) * (chi8 p ^ 2 * hj_sq + hc8_sq)
  · rw [hcm_rec]; linear_combination -(p : ℤ) * jacobiSym (n : ℤ) p ^ k * cmCoeff (p ^ k) * hj_sq

abbrev qChar (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℤ := quadraticChar (ZMod p)
lemma qChar_intCast {p : ℕ} [Fact p.Prime] (a : ℤ) : qChar p (a : ZMod p) = legendreSym p a := rfl

lemma qChar_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : qChar p (-1) = if p % 4 = 1 then 1 else -1 := by
  rw [show qChar p (-1) = legendreSym p (-1) by rw [← qChar_intCast]; simp, legendreSym.at_neg_one hp2]
  have hp : p.Prime := Fact.out
  rw [show ((p : ℕ) : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) by
    conv_lhs => rw [← Nat.div_add_mod p 4]
    push_cast; rw [show (4 : ZMod 4) = 0 from rfl, zero_mul, zero_add]]
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by have := hp.eq_two_or_odd; omega) with h | h <;> simp [h]

lemma qChar_eq_one_or_neg_one {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) : qChar p x = 1 ∨ qChar p x = -1 :=
  quadraticChar_dichotomy (F := ZMod p) hx

lemma qChar_sq_eq_one {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) : qChar p (x ^ 2) = 1 := quadraticChar_sq_one' hx

lemma sum_qChar_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : ∑ x : ZMod p, qChar p x = 0 :=
  MulChar.sum_eq_zero_of_ne_one (quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n]))

lemma card_curve_mod_p (a : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hpa : ¬ (p : ℤ) ∣ a) :
    let W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, (-a : ZMod p), 0⟩
    (p : ℤ) + 1 - Nat.card W.toAffine.Point = - ∑ x : ZMod p, qChar p (x ^ 3 - (a : ZMod p) * x) := by
  intro W; have hp : p.Prime := Fact.out
  have ha0 : (a : ZMod p) ≠ 0 := fun h ↦ hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  have h20 : (2 : ZMod p) ≠ 0 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)))
  have hns : ∀ x y : ZMod p, W.toAffine.Equation x y → W.toAffine.Nonsingular x y := fun x y heq ↦ by
    rw [Affine.nonsingular_iff']; refine ⟨heq, ?_⟩
    by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; simp only [W, Affine.equation_iff'] at heq h1 h2
    have hy0 : y = 0 := mul_left_cancel₀ h20 (by linear_combination h2); rw [hy0] at heq h1
    have h2ax : (2 : ZMod p) * (a : ZMod p) * x = 0 := by linear_combination -x * h1 + 3 * heq
    rcases mul_eq_zero.mp h2ax with h2a | hx0
    · exact ha0 (mul_left_cancel₀ h20 (by simpa using h2a))
    · rw [hx0] at h1; exact ha0 (by linear_combination h1)
  let S : Finset (ZMod p × ZMod p) := univ.filter (fun P ↦ P.2 ^ 2 = P.1 ^ 3 - (a : ZMod p) * P.1)
  have heq_iff : ∀ x y : ZMod p, W.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - (a : ZMod p) * x := fun x y ↦ by
    simp only [W, Affine.equation_iff']; constructor <;> intro h <;> linear_combination h
  let e : W.toAffine.Point ≃ Option S :=
    { toFun := fun | .zero => none | .some (x := x) (y := y) h => some ⟨(x, y), mem_filter.mpr ⟨mem_univ _, (heq_iff x y).mp h.1⟩⟩
      invFun := fun | none => .zero | some ⟨(x, y), h⟩ => .some (x := x) (y := y) (hns x y ((heq_iff x y).mpr (mem_filter.mp h).2))
      left_inv := fun P ↦ by cases P <;> rfl
      right_inv := fun Q ↦ by rcases Q with _ | ⟨⟨x, y⟩, h⟩ <;> rfl }
  have hcard_pt : Nat.card W.toAffine.Point = S.card + 1 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
  have hfib : (S.card : ℤ) = ∑ x : ZMod p, (1 + qChar p (x ^ 3 - (a : ZMod p) * x)) := by
    have hsplit : S.card = ∑ x : ZMod p, (univ.filter (fun y : ZMod p ↦ y ^ 2 = x ^ 3 - (a : ZMod p) * x)).card := by
      have : S = univ.biUnion (fun x : ZMod p ↦ (univ.filter (fun y : ZMod p ↦ y ^ 2 = x ^ 3 - (a : ZMod p) * x)).image (fun y ↦ (x, y))) := by
        ext ⟨x, y⟩; simp [S]
      rw [this, card_biUnion]
      · exact sum_congr rfl fun _ _ ↦ card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)
      · intro x₁ _ x₂ _ hne; change Disjoint _ _; rw [disjoint_left]; intro P h1 h2
        obtain ⟨y₁, _, rfl⟩ := mem_image.mp h1; obtain ⟨y₂, _, h2'⟩ := mem_image.mp h2; exact hne (Prod.mk.inj h2').1.symm
    rw [hsplit, Nat.cast_sum]; refine sum_congr rfl fun x _ ↦ ?_
    have h4 := quadraticChar_card_sqrts (by rwa [ZMod.ringChar_zmod_n] : ringChar (ZMod p) ≠ 2) (x ^ 3 - (a : ZMod p) * x)
    rw [show ({y : ZMod p | y ^ 2 = x ^ 3 - (a : ZMod p) * x}.toFinset) = univ.filter (fun y : ZMod p ↦ y ^ 2 = x ^ 3 - (a : ZMod p) * x) by ext; simp] at h4
    linarith
  rw [hcard_pt]; push_cast; rw [hfib, sum_add_distrib, sum_const, card_univ, ZMod.card p, nsmul_eq_mul, mul_one]; ring

lemma sum_cubic_mod_four_eq_three (a : ℤ) {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    ∑ x : ZMod p, qChar p (x ^ 3 - (a : ZMod p) * x) = 0 := by
  have hneg : qChar p (-1) = -1 := by rw [qChar_neg_one (by omega), if_neg (by omega)]
  have h1 : ∑ x : ZMod p, qChar p ((-x) ^ 3 - (a : ZMod p) * (-x)) = ∑ x : ZMod p, qChar p (x ^ 3 - (a : ZMod p) * x) :=
    Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun _ ↦ rfl)
  have h2 : ∑ x : ZMod p, qChar p ((-x) ^ 3 - (a : ZMod p) * (-x)) = -(∑ x : ZMod p, qChar p (x ^ 3 - (a : ZMod p) * x)) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ ↦ by
      rw [show (-x) ^ 3 - (a : ZMod p) * (-x) = (-1) * (x ^ 3 - (a : ZMod p) * x) by ring, map_mul, hneg, neg_one_mul]
  linarith

lemma sum_cubic_twist_sq (D n : ℤ) {p : ℕ} [Fact p.Prime] (hpn : ¬ (p : ℤ) ∣ n) :
    ∑ x : ZMod p, qChar p (x ^ 3 - ((D * n ^ 2 : ℤ) : ZMod p) * x) =
      legendreSym p n * ∑ x : ZMod p, qChar p (x ^ 3 - (D : ZMod p) * x) := by
  have hn0 : (n : ZMod p) ≠ 0 := fun h ↦ hpn ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h)
  rw [← Fintype.sum_equiv (Equiv.mulLeft₀ (n : ZMod p) hn0) _ _ (fun _ ↦ rfl), mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [Equiv.mulLeft₀_apply]
  rw [show ((n : ZMod p) * x) ^ 3 - ((D * n ^ 2 : ℤ) : ZMod p) * ((n : ZMod p) * x) =
      (n : ZMod p) ^ 2 * ((n : ZMod p) * (x ^ 3 - (D : ZMod p) * x)) by push_cast; ring,
    map_mul, qChar_sq_eq_one hn0, one_mul, map_mul, qChar_intCast]

lemma ap_E4_jacobi {p : ℕ} [Fact p.Prime] (hp1 : p % 4 = 1) :
    ∃ A B : ℤ, - ∑ x : ZMod p, qChar p (x ^ 3 - (4 : ZMod p) * x) = 2 * A ∧ A ^ 2 + B ^ 2 = p := by
  have hp : p.Prime := Fact.out; have hp2 : p ≠ 2 := by omega
  have hneg1 : qChar p (-1) = 1 := by rw [qChar_neg_one hp2, if_pos hp1]
  have h20 : (2 : ZMod p) ≠ 0 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)))
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  let I : GaussianInt := ⟨0, 1⟩
  have hI4 : I ^ 4 = 1 := by decide
  have hI2 : I ^ 2 = -1 := by decide
  have hIstar : star I = I ^ 3 := by decide
  have hex_k : ∀ x : (ZMod p)ˣ, ∃ k : ℕ, g ^ k = x := fun x ↦ by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    have hpos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by have := hp.one_lt; omega
    refine ⟨(m % ((p - 1 : ℕ) : ℤ)).toNat, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m hpos.ne'), ← hm]
    conv_rhs => rw [← Int.emod_add_mul_ediv m ((p - 1 : ℕ) : ℤ)]
    rw [zpow_add, zpow_mul, show g ^ ((p - 1 : ℕ) : ℤ) = 1 by rw [← hord, zpow_natCast, pow_orderOf_eq_one], one_zpow, mul_one]
  classical
  let ψ : ZMod p → GaussianInt := fun x ↦ if hx : x = 0 then 0 else I ^ (hex_k (Units.mk0 x hx)).choose
  have hψ_pow : ∀ k : ℕ, ψ (g ^ k : (ZMod p)ˣ) = I ^ k := fun k ↦ by
    have hne : ((g ^ k : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
    simp only [ψ, dif_neg hne]; set m := (hex_k (Units.mk0 _ hne)).choose
    have hm : g ^ (m : ℤ) = g ^ (k : ℤ) := by simpa using Units.ext (by simpa using congrArg Units.val (hex_k (Units.mk0 _ hne)).choose_spec)
    rw [zpow_eq_zpow_iff_modEq, hord] at hm
    have h4 : (4 : ℤ) ∣ (m : ℤ) - (k : ℤ) := dvd_trans (by omega) (Int.modEq_iff_dvd.mp hm.symm)
    rw [← Nat.div_add_mod m 4, ← Nat.div_add_mod k 4, pow_add, pow_add, pow_mul, pow_mul, hI4, one_pow, one_pow, show m % 4 = k % 4 by omega]
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = 1 := by simpa using hψ_pow 0
  have hψ_mul : ∀ x y : ZMod p, ψ (x * y) = ψ x * ψ y := fun x y ↦ by
    by_cases hx : x = 0; · simp [hx, hψ0]
    by_cases hy : y = 0; · simp [hy, hψ0]
    obtain ⟨a, ha⟩ := hex_k (Units.mk0 x hx); obtain ⟨b, hb⟩ := hex_k (Units.mk0 y hy)
    have hxa : x = (g ^ a : (ZMod p)ˣ) := by simpa using (congrArg Units.val ha).symm
    have hyb : y = (g ^ b : (ZMod p)ˣ) := by simpa using (congrArg Units.val hb).symm
    rw [show x * y = (g ^ (a + b) : (ZMod p)ˣ) by rw [hxa, hyb, pow_add]; simp, hxa, hyb, hψ_pow, hψ_pow, hψ_pow, pow_add]
  have hψ_sq : ∀ x : ZMod p, ψ x ^ 2 = (qChar p x : GaussianInt) := fun x ↦ by
    by_cases hx : x = 0; · simp [hx, hψ0]
    obtain ⟨a, ha⟩ := hex_k (Units.mk0 x hx)
    have hxa : x = (g ^ a : (ZMod p)ˣ) := by simpa using (congrArg Units.val ha).symm
    have hq_g : qChar p (g : ZMod p) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr fun ⟨r, hr⟩ ↦ by
      obtain ⟨c, hc⟩ := hex_k (Units.mk0 r fun h0 ↦ Units.ne_zero g (by rw [hr, h0, mul_zero]))
      have hgc : g ^ (1 : ℤ) = g ^ ((2 * c : ℕ) : ℤ) := Units.ext (by
        have h1 := congrArg Units.val hc; simp only [Units.val_mk0] at h1
        rw [zpow_one, zpow_natCast, two_mul, pow_add, Units.val_mul, h1, ← hr])
      rw [zpow_eq_zpow_iff_modEq, hord] at hgc
      have : (2 : ℤ) ∣ ((2 * c : ℕ) : ℤ) - 1 := dvd_trans (by omega) (Int.modEq_iff_dvd.mp hgc); omega
    rw [hxa, hψ_pow, ← pow_mul, mul_comm a 2, pow_mul, hI2, Units.val_pow_eq_pow_val, map_pow, hq_g]; push_cast; rfl
  have hψ_norm : ∀ x : ZMod p, x ≠ 0 → (ψ x).norm = 1 := fun x hx ↦ by
    obtain ⟨a, ha⟩ := hex_k (Units.mk0 x hx)
    rw [show x = (g ^ a : (ZMod p)ˣ) by simpa using (congrArg Units.val ha).symm, hψ_pow, norm_pow_eq, show I.norm = 1 by decide, one_pow]
  have hψ_star : ∀ x : ZMod p, x ≠ 0 → star (ψ x) = ψ x⁻¹ := fun x hx ↦ by
    have h1 : ψ x * star (ψ x) = 1 := by rw [← Zsqrtd.norm_eq_mul_conj, hψ_norm x hx]; simp
    exact mul_left_cancel₀ (fun h0 ↦ zero_ne_one (by rwa [h0, zero_mul] at h1)) (h1.trans (show (1 : GaussianInt) = ψ x * ψ x⁻¹ by rw [← hψ_mul, mul_inv_cancel₀ hx, hψ1]))
  have hψ_sum : ∑ x : ZMod p, ψ x = 0 := by
    have h1 := Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) (Units.ne_zero g)) (fun x ↦ ψ ((g : ZMod p) * x)) ψ (fun _ ↦ rfl)
    have h2 : ∑ x : ZMod p, ψ ((g : ZMod p) * x) = I * ∑ x : ZMod p, ψ x := by
      rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by rw [hψ_mul, show ψ (g : ZMod p) = I by simpa using hψ_pow 1]
    exact (mul_eq_zero.mp (show (I - 1) * ∑ x : ZMod p, ψ x = 0 by linear_combination h2.symm.trans h1)).resolve_left (by decide)
  have hψ_cube_sum : ∑ x : ZMod p, ψ x * (qChar p x : GaussianInt) = 0 := by
    rw [show ∑ x : ZMod p, ψ x * (qChar p x : GaussianInt) = ∑ x : ZMod p, star (ψ x) from sum_congr rfl fun x _ ↦ by
      by_cases hx : x = 0; · simp [hx, hψ0]
      rw [← hψ_sq, ← pow_succ']
      obtain ⟨a, ha⟩ := hex_k (Units.mk0 x hx)
      rw [show x = (g ^ a : (ZMod p)ˣ) by simpa using (congrArg Units.val ha).symm, hψ_pow, star_pow, hIstar, ← pow_mul, ← pow_mul, mul_comm],
      ← star_sum, hψ_sum, star_zero]
  let J : GaussianInt := ∑ x : ZMod p, ψ x * (qChar p (1 - x) : GaussianInt)
  have hJ_norm : J.norm = p := Int.cast_injective (α := GaussianInt) (by
    rw [Zsqrtd.norm_eq_mul_conj, show star J = ∑ y : ZMod p, star (ψ y) * (qChar p (1 - y) : GaussianInt) by
      simp only [J, star_sum, star_mul, star_intCast, mul_comm], sum_mul]
    have hswap : ∑ x : ZMod p, (ψ x * (qChar p (1 - x) : GaussianInt)) * ∑ y : ZMod p, star (ψ y) * (qChar p (1 - y) : GaussianInt) =
        ∑ y : ZMod p, ∑ x : ZMod p, ψ x * star (ψ y) * ((qChar p ((1 - x) * (1 - y)) : ℤ) : GaussianInt) := by
      simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by rw [map_mul, Int.cast_mul]; ring
    have hsub : ∀ y : ZMod p, ∑ x : ZMod p, ψ x * star (ψ y) * ((qChar p ((1 - x) * (1 - y)) : ℤ) : GaussianInt) =
        if y = 0 then 0 else ∑ u : ZMod p, ψ u * ((qChar p ((1 - u * y) * (1 - y)) : ℤ) : GaussianInt) := fun y ↦ by
      split_ifs with hy; · simp [hy, hψ0]
      · rw [← Fintype.sum_equiv (Equiv.mulRight₀ y hy) _ _ (fun u ↦ by
          simp only [Equiv.mulRight₀_apply]; rw [hψ_mul, mul_assoc (ψ u), hψ_star y hy, ← hψ_mul, mul_inv_cancel₀ hy, hψ1, mul_one])]
    rw [hswap]; simp_rw [hsub]; rw [sum_ite, sum_const_zero, zero_add, sum_comm]
    have hinner : ∀ u : ZMod p, u ≠ 0 → ∑ y ∈ univ.filter (fun y : ZMod p ↦ ¬ y = 0), ((qChar p ((1 - u * y) * (1 - y)) : ℤ) : GaussianInt) =
        if u = 1 then ((p - 2 : ℤ) : GaussianInt) else -((qChar p u : ℤ) : GaussianInt) - 1 := fun u _ ↦ by
      have hfull : ∑ y : ZMod p, qChar p ((1 - u * y) * (1 - y)) = 1 + ∑ y ∈ univ.filter (fun y : ZMod p ↦ ¬ y = 0), qChar p ((1 - u * y) * (1 - y)) := by
        rw [← add_sum_erase univ (fun y : ZMod p ↦ qChar p ((1 - u * y) * (1 - y))) (mem_univ 0)]
        simp only [mul_zero, sub_zero, mul_one, _root_.map_one]; congr 1; exact sum_congr (by ext y; simp) (fun _ _ ↦ rfl)
      have heval : ∑ y : ZMod p, qChar p ((1 - u * y) * (1 - y)) = if u = 1 then (p : ℤ) - 1 else - qChar p u := by
        split_ifs with hu1
        · subst hu1
          rw [← add_sum_erase univ _ (mem_univ 1), show (1 - 1 * 1) * (1 - 1 : ZMod p) = 0 by ring, MulChar.map_zero, zero_add,
            sum_congr rfl fun y hy ↦ by rw [one_mul, ← sq, qChar_sq_eq_one (sub_ne_zero.mpr (Ne.symm (mem_erase.mp hy).1))],
            sum_const, card_erase_of_mem (mem_univ 1), card_univ, ZMod.card p, nsmul_eq_mul, mul_one]; have := hp.pos; omega
        · have h1m : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
          rw [← add_sum_erase univ _ (mem_univ 1), show (1 - u * 1) * (1 - 1 : ZMod p) = 0 by ring, MulChar.map_zero, zero_add]
          have hbij : ∑ y ∈ univ.erase 1, qChar p ((1 - u * y) * (1 - y)) = ∑ t ∈ univ.erase u, qChar p t := by
            refine sum_bij' (fun y _ ↦ (1 - u * y) * (1 - y)⁻¹) (fun t _ ↦ (t - 1) * (t - u)⁻¹) ?_ ?_ ?_ ?_ ?_
            · intro y hy; have hy1 : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (mem_erase.mp hy).1)
              exact mem_erase.mpr ⟨fun h ↦ h1m (by have := congrArg (· * (1 - y)) h; rw [mul_assoc, inv_mul_cancel₀ hy1, mul_one] at this; linear_combination this), mem_univ _⟩
            · intro t ht; have htu : t - u ≠ 0 := sub_ne_zero.mpr (mem_erase.mp ht).1
              exact mem_erase.mpr ⟨fun h ↦ h1m (by have := congrArg (· * (t - u)) h; rw [mul_assoc, inv_mul_cancel₀ htu, mul_one, one_mul] at this; linear_combination -this), mem_univ _⟩
            · intro y hy; have hy1 : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (mem_erase.mp hy).1)
              have hne : (1 - u * y) * (1 - y)⁻¹ - u ≠ 0 := by rw [show (1 - u * y) * (1 - y)⁻¹ - u = (1 - u) * (1 - y)⁻¹ by field_simp [hy1]; ring]; exact mul_ne_zero h1m (inv_ne_zero hy1)
              rw [show (1 - u * y) * (1 - y)⁻¹ - 1 = y * ((1 - u * y) * (1 - y)⁻¹ - u) by field_simp [hy1]; ring, mul_assoc, mul_inv_cancel₀ hne, mul_one]
            · intro t ht; have htu : t - u ≠ 0 := sub_ne_zero.mpr (mem_erase.mp ht).1
              have hne : 1 - (t - 1) * (t - u)⁻¹ ≠ 0 := by rw [show 1 - (t - 1) * (t - u)⁻¹ = (1 - u) * (t - u)⁻¹ by field_simp [htu]; ring]; exact mul_ne_zero h1m (inv_ne_zero htu)
              field_simp [htu, hne, h1m]; ring
            · intro y hy; have hy1 : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (mem_erase.mp hy).1)
              rw [show (1 - u * y) * (1 - y) = ((1 - u * y) * (1 - y)⁻¹) * (1 - y) ^ 2 by field_simp [hy1], map_mul, qChar_sq_eq_one hy1, mul_one]
          have htot := sum_qChar_eq_zero (p := p) hp2; rw [← add_sum_erase _ _ (mem_univ u)] at htot; rw [hbij]; linarith
      have hint : ∑ y ∈ univ.filter (fun y : ZMod p ↦ ¬ y = 0), qChar p ((1 - u * y) * (1 - y)) = if u = 1 then (p : ℤ) - 2 else - qChar p u - 1 := by
        split_ifs at heval ⊢ <;> linarith
      rw [← Int.cast_sum, hint]; split_ifs <;> push_cast <;> rfl
    have hterm : ∀ u : ZMod p, ψ u * ∑ y ∈ univ.filter (fun y : ZMod p ↦ ¬ y = 0), ((qChar p ((1 - u * y) * (1 - y)) : ℤ) : GaussianInt) =
        (if u = 1 then (p : GaussianInt) else 0) - ψ u * (qChar p u : GaussianInt) - ψ u := fun u ↦ by
      by_cases hu0 : u = 0; · simp [hu0, hψ0]
      · rw [hinner u hu0]
        split_ifs with hu1
        · subst hu1; rw [hψ1, _root_.map_one]; push_cast; ring
        · ring
    simp_rw [← mul_sum, hterm, sum_sub_distrib, hψ_cube_sum, hψ_sum, sub_zero]; simp)
  have hJ_re : 2 * J.re = ∑ w : ZMod p, qChar p (w ^ 3 - w) := by
    have hre : 2 * J.re = ∑ u : ZMod p, (ψ u + star (ψ u)).re * qChar p (1 - u) := by
      have h2J : ((2 * J.re : ℤ) : GaussianInt) = ∑ u : ZMod p, (ψ u + star (ψ u)) * (qChar p (1 - u) : GaussianInt) := by
        rw [show ((2 * J.re : ℤ) : GaussianInt) = J + star J by apply Zsqrtd.ext <;> simp [two_mul],
          show star J = ∑ u : ZMod p, star (ψ u) * (qChar p (1 - u) : GaussianInt) by simp only [J, star_sum, star_mul, star_intCast, mul_comm],
          ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
      have h := congrArg Zsqrtd.re h2J; rw [Zsqrtd.re_intCast] at h
      rw [h, sum_re_eq]; exact sum_congr rfl fun _ _ ↦ by simp
    have hfib_sq : ∀ u : ZMod p, (ψ u + star (ψ u)).re = ∑ w ∈ univ.filter (fun w : ZMod p ↦ w ^ 2 = u), qChar p w := fun u ↦ by
      by_cases hu0 : u = 0
      · subst hu0; rw [hψ0, star_zero, add_zero, show univ.filter (fun w : ZMod p ↦ w ^ 2 = 0) = {0} by ext w; simp, sum_singleton, MulChar.map_zero]; rfl
      · by_cases hsq : IsSquare u
        · obtain ⟨w0, hw0⟩ := hsq; have hw0_ne : w0 ≠ 0 := fun h ↦ hu0 (by rw [hw0, h, mul_zero])
          have hset : univ.filter (fun w : ZMod p ↦ w ^ 2 = u) = {w0, -w0} := by
            ext w; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hw0, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
          rw [hset, sum_pair (fun h ↦ hw0_ne (mul_left_cancel₀ h20 (by linear_combination h))),
            show qChar p (-w0) = qChar p w0 by rw [show -w0 = (-1) * w0 by ring, map_mul, hneg1, one_mul],
            show ψ u = (qChar p w0 : GaussianInt) by rw [hw0, hψ_mul, ← sq, hψ_sq w0], star_intCast]; simp
        · rw [show univ.filter (fun w : ZMod p ↦ w ^ 2 = u) = ∅ from eq_empty_iff_forall_notMem.mpr fun w hw ↦ hsq ⟨w, by rw [← sq, (mem_filter.mp hw).2]⟩, sum_empty]
          have hsqψ : ψ u ^ 2 = -1 := by rw [hψ_sq, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]; simp
          rcases unit_cases (hψ_norm u hu0) with h | h | h | h <;> rw [h] at hsqψ ⊢ <;> first | exact absurd hsqψ (by decide) | decide
    rw [hre]; simp_rw [hfib_sq, sum_mul]
    have hpart : ∑ u : ZMod p, ∑ w ∈ univ.filter (fun w : ZMod p ↦ w ^ 2 = u), qChar p w * qChar p (1 - u) = ∑ w : ZMod p, qChar p w * qChar p (1 - w ^ 2) := by
      conv_rhs => rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun w : ZMod p ↦ w ^ 2) (fun _ _ ↦ mem_univ _)]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ hw ↦ by rw [(mem_filter.mp hw).2]
    rw [hpart]; exact sum_congr rfl fun w _ ↦ by rw [← map_mul, show w * (1 - w ^ 2) = (-1) * (w ^ 3 - w) by ring, map_mul, hneg1, one_mul]
  have htw := sum_cubic_twist_sq (p := p) 1 2 (fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast hd)))
  have hap_rel : - ∑ x : ZMod p, qChar p (x ^ 3 - (4 : ZMod p) * x) = 2 * (-legendreSym p 2 * J.re) := by
    have htw' : ∑ x : ZMod p, qChar p (x ^ 3 - (4 : ZMod p) * x) = legendreSym p 2 * ∑ x : ZMod p, qChar p (x ^ 3 - x) := by
      simpa [show (((1 : ℤ) * 2 ^ 2 : ℤ) : ZMod p) = (4 : ZMod p) by norm_num] using htw
    rw [htw', ← hJ_re]; ring
  have hleg2 : legendreSym p 2 ^ 2 = 1 := by rw [← chi8_prime_eq_legendre hp2]; unfold chi8; simp [show p % 2 = 1 by omega]
  have hJn : J.re ^ 2 + J.im ^ 2 = p := by rw [← norm_eq_sq_add_sq, hJ_norm]
  exact ⟨-legendreSym p 2 * J.re, J.im, hap_rel, by nlinarith [hleg2, hJn]⟩

lemma ap_E4_mod_eight {p : ℕ} [Fact p.Prime] (hp1 : p % 4 = 1) :
    (- ∑ x : ZMod p, qChar p (x ^ 3 - (4 : ZMod p) * x)) % 8 = 2 := by
  have hp : p.Prime := Fact.out; have hp2 : p ≠ 2 := by omega
  have hneg1 : qChar p (-1) = 1 := by rw [qChar_neg_one hp2, if_pos hp1]
  have h20 : (2 : ZMod p) ≠ 0 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)))
  have h40 : (4 : ZMod p) ≠ 0 := by rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h20 h20
  obtain ⟨i0, hi0⟩ : IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hi0_sq : i0 ^ 2 = -1 := by rw [sq, ← hi0]
  have hi0_ne : i0 ≠ 0 := fun h ↦ by rw [h, zero_pow two_ne_zero] at hi0_sq; exact neg_ne_zero.mpr one_ne_zero hi0_sq.symm
  let F : ZMod p → ℤ := fun x ↦ 1 + qChar p (x ^ 3 - 4 * x)
  have hF_neg : ∀ x : ZMod p, F (-x) = F x := fun x ↦ by
    dsimp [F]; rw [show (-x) ^ 3 - 4 * (-x) = (-1) * (x ^ 3 - 4 * x) by ring, map_mul, hneg1, one_mul]
  have hF_inv : ∀ x : ZMod p, x ≠ 0 → F (-4 * x⁻¹) = F x := fun x hx ↦ by
    dsimp [F]; rw [show (-4 * x⁻¹) ^ 3 - 4 * (-4 * x⁻¹) = (4 * (x ^ 2)⁻¹) ^ 2 * (x ^ 3 - 4 * x) by field_simp [hx]; ring,
      map_mul, qChar_sq_eq_one (mul_ne_zero h40 (inv_ne_zero (pow_ne_zero 2 hx))), one_mul]
  let S0 : Finset (ZMod p) := {0, 2, -2, 2 * i0, -(2 * i0)}
  let U : Finset (ZMod p) := univ \ S0
  have hU_iff : ∀ x : ZMod p, x ∈ U ↔ x ≠ 0 ∧ x ^ 2 ≠ 4 ∧ x ^ 2 ≠ -4 := fun x ↦ by
    dsimp only [U, S0]; rw [Finset.mem_sdiff, and_iff_right (mem_univ x)]
    simp only [mem_insert, mem_singleton, not_or]
    have hsq4 : x ^ 2 = 4 ↔ x = 2 ∨ x = -2 := by rw [show (4 : ZMod p) = 2 ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg]
    have hsqm4 : x ^ 2 = -4 ↔ x = 2 * i0 ∨ x = -(2 * i0) := by rw [show (-4 : ZMod p) = (2 * i0) ^ 2 by rw [mul_pow, hi0_sq]; ring, sq_eq_sq_iff_eq_or_eq_neg]
    rw [ne_eq, ne_eq, ne_eq, hsq4, hsqm4, not_or, not_or]; tauto
  let orb : ZMod p → Finset (ZMod p) := fun x ↦ {x, -x, -4 * x⁻¹, 4 * x⁻¹}
  have horb_mem : ∀ x ∈ U, ∀ y ∈ orb x, y ∈ U ∧ orb y = orb x ∧ F y = F x := fun x hx y hy ↦ by
    obtain ⟨hx0, hx4, hxm4⟩ := (hU_iff x).mp hx
    have hmul_x2 : (-4 * x⁻¹) ^ 2 * x ^ 2 = 16 := by
      rw [mul_pow, mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hx0), mul_one]; ring
    have hi4 : (-4 * x⁻¹) ^ 2 ≠ 4 := fun h ↦ hx4 (mul_left_cancel₀ h40 (by rw [h] at hmul_x2; linear_combination hmul_x2))
    have him4 : (-4 * x⁻¹) ^ 2 ≠ -4 := fun h ↦ hxm4 (mul_left_cancel₀ h40 (by rw [h] at hmul_x2; linear_combination -hmul_x2))
    have ha1 : -4 * (-4 * x⁻¹)⁻¹ = x := by rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr h40), one_mul]
    have ha2 : 4 * (-4 * x⁻¹)⁻¹ = -x := by rw [mul_inv, inv_inv, inv_neg, neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ h40, one_mul]
    have ha3 : 4 * (4 * x⁻¹)⁻¹ = x := by rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ h40, one_mul]
    have ha4 : -4 * (4 * x⁻¹)⁻¹ = -x := by rw [neg_mul, ha3]
    simp only [orb, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨hx, rfl, rfl⟩
    · refine ⟨(hU_iff _).mpr ⟨neg_ne_zero.mpr hx0, by simpa using hx4, by simpa using hxm4⟩, ?_, hF_neg x⟩
      ext z; simp only [orb, mem_insert, mem_singleton, neg_neg, inv_neg, mul_neg, neg_mul]; tauto
    · refine ⟨(hU_iff _).mpr ⟨mul_ne_zero (neg_ne_zero.mpr h40) (inv_ne_zero hx0), hi4, him4⟩, ?_, hF_inv x hx0⟩
      ext z; simp only [orb, mem_insert, mem_singleton, show -(-4 * x⁻¹) = 4 * x⁻¹ by ring, ha1, ha2]; tauto
    · refine ⟨(hU_iff _).mpr ⟨mul_ne_zero h40 (inv_ne_zero hx0), by rwa [show (4 * x⁻¹) ^ 2 = (-4 * x⁻¹) ^ 2 by ring],
        by rwa [show (4 * x⁻¹) ^ 2 = (-4 * x⁻¹) ^ 2 by ring]⟩, ?_, by rw [show 4 * x⁻¹ = -(-4 * x⁻¹) by ring, hF_neg, hF_inv x hx0]⟩
      ext z; simp only [orb, mem_insert, mem_singleton, show -(4 * x⁻¹) = -4 * x⁻¹ by ring, ha3, ha4]; tauto
  have horb_card : ∀ x ∈ U, (orb x).card = 4 := fun x hx ↦ by
    obtain ⟨hx0, hx4, hxm4⟩ := (hU_iff x).mp hx
    have hmul : ∀ c : ZMod p, (c * x⁻¹) * x = c := fun c ↦ by rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    have h1 : x ≠ -x := fun h ↦ hx0 (mul_left_cancel₀ h20 (by linear_combination h))
    have h2 : x ≠ -4 * x⁻¹ := fun h ↦ hxm4 (by have := congrArg (· * x) h; rw [hmul] at this; linear_combination this)
    have h3 : x ≠ 4 * x⁻¹ := fun h ↦ hx4 (by have := congrArg (· * x) h; rw [hmul] at this; linear_combination this)
    have h4 : -x ≠ -4 * x⁻¹ := fun h ↦ hx4 (by have := congrArg (· * x) h; rw [hmul] at this; linear_combination -this)
    have h5 : -x ≠ 4 * x⁻¹ := fun h ↦ hxm4 (by have := congrArg (· * x) h; rw [hmul] at this; linear_combination -this)
    have h6 : -4 * x⁻¹ ≠ 4 * x⁻¹ := fun h ↦ mul_ne_zero h40 (inv_ne_zero hx0) (mul_left_cancel₀ h20 (by linear_combination -h))
    dsimp only [orb]; rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simpa using h6
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h4, h5⟩
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h1, h2, h3⟩
  have hU_dvd8 : (8 : ℤ) ∣ ∑ x ∈ U, F x := by
    have hbi : U = (U.image orb).biUnion id := by
      ext x; simp only [mem_biUnion, mem_image, id]
      exact ⟨fun hx ↦ ⟨orb x, ⟨x, hx, rfl⟩, by simp [orb]⟩, fun ⟨_, ⟨y, hy, rfl⟩, hxy⟩ ↦ (horb_mem y hy x hxy).1⟩
    have hdisj : Set.PairwiseDisjoint (↑(U.image orb) : Set (Finset (ZMod p))) id := fun O₁ hO₁ O₂ hO₂ hne ↦ by
      obtain ⟨x₁, hx₁, rfl⟩ := mem_image.mp (mem_coe.mp hO₁); obtain ⟨x₂, hx₂, rfl⟩ := mem_image.mp (mem_coe.mp hO₂)
      rw [Function.onFun, id, id, disjoint_left]; intro y hy₁ hy₂; exact hne ((horb_mem x₁ hx₁ y hy₁).2.1.symm.trans (horb_mem x₂ hx₂ y hy₂).2.1)
    rw [hbi, sum_biUnion hdisj]; refine dvd_sum fun O hO ↦ ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hO; obtain ⟨hx0, hx4, _⟩ := (hU_iff x).mp hx
    rw [id, sum_congr rfl (fun y hy ↦ (horb_mem x hx y hy).2.2), sum_const, horb_card x hx, nsmul_eq_mul]
    have hne0 : x ^ 3 - 4 * x ≠ 0 := by rw [show x ^ 3 - 4 * x = x * (x ^ 2 - 4) by ring]; exact mul_ne_zero hx0 (sub_ne_zero.mpr hx4)
    have ⟨k, hk⟩ : 2 ∣ F x := by dsimp [F]; rcases qChar_eq_one_or_neg_one hne0 with h | h <;> rw [h] <;> decide
    exact ⟨k, by rw [hk]; ring⟩
  have hqi0 : qChar p i0 = if p % 8 = 1 then 1 else -1 := by
    have hpow : (qChar p i0 : ZMod p) = ((-1 : ZMod p)) ^ ((p - 1) / 4) := by
      rw [show qChar p i0 = legendreSym p i0.val by rw [← qChar_intCast]; simp, legendreSym.eq_pow]
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; rw [show p / 2 = 2 * ((p - 1) / 4) by omega, pow_mul, hi0_sq]
    have hne : (1 : ZMod p) ≠ -1 := fun h ↦ h20 (by linear_combination h)
    split_ifs with h8
    · rw [(Nat.even_iff.mpr (by omega) : Even ((p - 1) / 4)).neg_one_pow] at hpow
      exact (qChar_eq_one_or_neg_one hi0_ne).elim id fun h ↦ by rw [h] at hpow; exact (hne (by simpa using hpow.symm)).elim
    · rw [(Nat.odd_iff.mpr (by omega) : Odd ((p - 1) / 4)).neg_one_pow] at hpow
      exact (qChar_eq_one_or_neg_one hi0_ne).elim (fun h ↦ by rw [h] at hpow; exact (hne (by simpa using hpow)).elim) id
  have hi_ne : i0 ≠ 1 ∧ i0 ≠ -1 := ⟨fun h ↦ h20 (by rw [h, one_pow] at hi0_sq; linear_combination hi0_sq),
    fun h ↦ h20 (by rw [h, neg_one_sq] at hi0_sq; linear_combination hi0_sq)⟩
  have h2i_ne : 2 * i0 ≠ 0 := mul_ne_zero h20 hi0_ne
  have hS0_sum : ∑ x ∈ S0, F x = 5 + 2 * qChar p i0 := by
    have hne2m : (2 : ZMod p) ≠ -2 := fun h ↦ h20 (mul_left_cancel₀ h20 (by linear_combination h))
    have hne2i : ∀ s : ZMod p, s = 1 ∨ s = -1 → (2 : ZMod p) ≠ s * (2 * i0) ∧ (-2 : ZMod p) ≠ s * (2 * i0) := fun s hs ↦ by
      rcases hs with rfl | rfl <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · exact hi_ne.1 (mul_left_cancel₀ h20 (by linear_combination -h))
      · exact hi_ne.2 (mul_left_cancel₀ h20 (by linear_combination -h))
      · exact hi_ne.2 (mul_left_cancel₀ h20 (by linear_combination h))
      · exact hi_ne.1 (mul_left_cancel₀ h20 (by linear_combination h))
    dsimp only [S0]
    rw [sum_insert (by simp [h20.symm, neg_ne_zero.mpr h20 |>.symm, h2i_ne.symm, neg_ne_zero.mpr h2i_ne |>.symm]),
      sum_insert (by simp [hne2m, by simpa using (hne2i 1 (Or.inl rfl)).1, by simpa using (hne2i (-1) (Or.inr rfl)).1]),
      sum_insert (by simp [by simpa using (hne2i 1 (Or.inl rfl)).2, by simpa using (hne2i (-1) (Or.inr rfl)).2]),
      sum_insert (by rw [mem_singleton]; exact fun h ↦ h2i_ne (mul_left_cancel₀ h20 (by linear_combination h))),
      sum_singleton]
    have hf2 : F 2 = 1 := by dsimp [F]; rw [show (2 : ZMod p) ^ 3 - 4 * 2 = 0 by ring, MulChar.map_zero]; ring
    have hf2i : F (2 * i0) = 1 + qChar p i0 := by
      dsimp [F]; rw [show (2 * i0) ^ 3 - 4 * (2 * i0) = (4 : ZMod p) ^ 2 * (-1) * i0 by linear_combination 8 * i0 * hi0_sq,
        map_mul, map_mul, qChar_sq_eq_one h40, hneg1, one_mul, one_mul]
    rw [show F 0 = 1 by simp [F], hF_neg 2, hf2, hF_neg (2 * i0), hf2i]; ring
  have htot : (p : ℤ) + ∑ x : ZMod p, qChar p (x ^ 3 - 4 * x) = ∑ x ∈ S0, F x + ∑ x ∈ U, F x := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ S0)]
    simp only [F, sum_add_distrib, sum_const, card_univ, ZMod.card p, nsmul_eq_mul, mul_one]
  obtain ⟨q8, hq8⟩ := hU_dvd8; rw [hS0_sum, hq8, hqi0] at htot; split_ifs at htot <;> omega

lemma ap_E4_eq_cmCoeff {p : ℕ} [Fact p.Prime] (hp1 : p % 4 = 1) :
    - ∑ x : ZMod p, qChar p (x ^ 3 - (4 : ZMod p) * x) = cmCoeff p := by
  have hp : p.Prime := Fact.out
  obtain ⟨A, B, hap_rel, hAB⟩ := ap_E4_jacobi (p := p) hp1
  have hA_mod4 : A % 4 = 1 := by have := ap_E4_mod_eight (p := p) hp1; rw [hap_rel] at this; omega
  have hB_even : B % 2 = 0 := by
    have h1 : A ^ 2 % 4 = 1 := by obtain ⟨k, hk⟩ : ∃ k, A = 4 * k + 1 := ⟨A / 4, by omega⟩; rw [hk]; ring_nf; omega
    rcases Int.emod_two_eq_zero_or_one B with h | h; · exact h
    · exfalso; obtain ⟨k, hk⟩ : ∃ k, B = 2 * k + 1 := ⟨B / 2, by omega⟩; have : B ^ 2 % 4 = 0 := by omega
      rw [hk] at this; ring_nf at this; omega
  let z : GaussianInt := ⟨A, B⟩
  have hzn : z.norm = p := by rw [norm_eq_sq_add_sq]; exact hAB
  obtain ⟨π, hπn, hπp, hcm_p, _, _⟩ := cmCoeff_prime_pow_mod_four_eq_one hp hp1
  have hπ_prime : Prime π := prime_of_norm_prime hp hπn
  have hdvd : π ∣ z * star z := by rw [← Zsqrtd.norm_eq_mul_conj, hzn, ← hπn, Zsqrtd.norm_eq_mul_conj]; exact dvd_mul_right π (star π)
  have hre_eq : ∀ (q u : GaussianInt), q.norm = p → isPrimary q → z = q * u → z.re = q.re := fun q u hqn hqp hzu ↦ by
    have hun : u.norm = 1 := by have := congrArg Zsqrtd.norm hzu; rw [Zsqrtd.norm_mul, hqn, hzn] at this; exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by linarith)
    rw [hzu, unit_eq_one_of_isPrimary hun hqp (by rw [mul_comm, ← hzu]; exact ⟨hA_mod4, hB_even⟩), mul_one]
  rw [hap_rel, hcm_p]
  rcases hπ_prime.dvd_or_dvd hdvd with ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [show A = z.re from rfl, hre_eq π u hπn hπp hu]
  · rw [show A = z.re from rfl, hre_eq (star π) (star u) (by simp [hπn]) (isPrimary_star hπp) (by rw [← star_star z, hu, star_mul, mul_comm])]; rfl

def ETw (D n : ℕ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -((D * n ^ 2 : ℕ) : ℚ), 0⟩

lemma LFunction_ETw {D n : ℕ} (hD : D = 1 ∨ D = 4) (hn : Squarefree n) (hodd : Odd n) (v : VariableChange ℚ) (m : ℕ) :
    (v • ETw D n).LFunction m = twCoeff D n m := by
  have hmult := isMultiplicative_LFunction (v • ETw D n)
  have hprime_pow : ∀ (p : ℕ) (hp : p.Prime) (k : ℕ), (v • ETw D n).LFunction (p ^ k) = twCoeff D n (p ^ k) := fun p hp k ↦ by
    rcases k with _ | j; · simp [hmult.map_one, twCoeff_one]
    set a : ℤ := -((D * n ^ 2 : ℕ) : ℤ)
    rw [show ETw D n = ⟨0, 0, 0, (a : ℚ), 0⟩ by simp [ETw, a]]
    rcases eq_or_ne p 2 with rfl | hp2
    · rw [twCoeff_two_pow]
      refine LFunction_prime_pow_additive a hp ⟨-32 * a ^ 3, by ring⟩ ⟨-24 * a, by ring⟩ ?_ v j
      obtain ⟨t, ht⟩ := hodd
      rcases hD with rfl | rfl
      · right; left; intro ⟨c, hc⟩
        have ha_odd : a % 2 = 1 := by dsimp [a]; rw [one_mul, ht]; push_cast; ring_nf; omega
        have : (2 : ℤ) ∣ a := Int.prime_two.dvd_of_dvd_pow (n := 3) (dvd_trans (by decide : (2 : ℤ) ∣ 64) ⟨-c, by norm_num at hc; linarith⟩)
        omega
      · right; right; exact ⟨rfl, by dsimp [a]; rw [ht]; push_cast; ring_nf; omega⟩
    · by_cases hpn : p ∣ n
      · rw [twCoeff_prime_pow_dvd D n hp hpn j]
        obtain ⟨t, rfl⟩ := hpn
        have hpa : (p : ℤ) ∣ a := ⟨-((D : ℤ) * p * t ^ 2), by dsimp [a]; ring⟩
        refine LFunction_prime_pow_additive a hp (dvd_mul_of_dvd_right (dvd_pow hpa (by decide)) _) (dvd_mul_of_dvd_right hpa _) (Or.inl fun h4 ↦ ?_) v j
        have hpt : ¬ p ∣ t := fun hd ↦ hp.not_isUnit (hn p (by obtain ⟨u, rfl⟩ := hd; exact ⟨u, by ring⟩))
        have h4n : p ^ 4 ∣ 48 * D * (p * t) ^ 2 := by exact_mod_cast (show (p : ℤ) ^ 4 ∣ (48 * D * (p * t) ^ 2 : ℕ) by convert h4 using 1; dsimp [a]; ring)
        have h2d : p ^ 2 ∣ 48 * D * t ^ 2 := by obtain ⟨c, hc⟩ := h4n; exact ⟨c, by have := hp.pos; nlinarith⟩
        have h2_48D : p ^ 2 ∣ 48 * D := ((hp.coprime_iff_not_dvd.mpr hpt).pow_right 2 |>.pow_left 2).dvd_of_dvd_mul_right h2d
        have hcop2 : Nat.Coprime (p ^ 2) 64 := (Nat.coprime_two_right.mpr (hp.odd_of_ne_two hp2)).pow_right 6 |>.pow_left 2
        have h2_3 : p ^ 2 ∣ 3 := by
          rcases hD with rfl | rfl
          · exact hcop2.dvd_of_dvd_mul_left (dvd_trans h2_48D ⟨4, by norm_num⟩)
          · exact hcop2.dvd_of_dvd_mul_left (by simpa [show 64 * 3 = 48 * 4 by norm_num] using h2_48D)
        have : 3 ≤ p := by have := hp.two_le; omega
        have := Nat.le_of_dvd (by decide) h2_3; nlinarith
      · have : Fact p.Prime := ⟨hp⟩; let WZ : WeierstrassCurve ℤ := ⟨0, 0, 0, a, 0⟩
        have hpa_nd : ¬ (p : ℤ) ∣ ((D * n ^ 2 : ℕ) : ℤ) := fun hd ↦ by
          rcases hp.dvd_mul.mp (by exact_mod_cast hd : p ∣ D * n ^ 2) with hD' | hn'
          · rcases hD with rfl | rfl; · exact hp.not_dvd_one hD'
            · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hD')))
          · exact hpn (hp.dvd_of_dvd_pow hn')
        have hΔ_nd : ¬ (p : ℤ) ∣ WZ.Δ := fun hd ↦ by
          rw [show WZ.Δ = -64 * a ^ 3 by simp [WZ, Δ, b₂, b₄, b₆, b₈]; ring] at hd
          have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
          rcases hpZ.dvd_or_dvd hd with h64 | ha3
          · have : p ∣ 2 ^ 6 := by exact_mod_cast (by obtain ⟨c, hc⟩ := h64; exact ⟨-c, by linarith⟩ : (p : ℤ) ∣ 2 ^ 6)
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this))
          · exact hpa_nd (by simpa [a] using hpZ.dvd_of_dvd_pow ha3)
        have hgood := LFunction_prime_pow_good WZ hp2 hΔ_nd v
        rw [show WZ.map (Int.castRingHom ℚ) = ⟨0, 0, 0, (a : ℚ), 0⟩ by ext <;> simp [WZ, WeierstrassCurve.map]] at hgood; dsimp only at hgood
        have hap_eq : (p : ℤ) + 1 - Nat.card (WZ.map (Int.castRingHom (ZMod p))).toAffine.Point = twCoeff D n p := by
          rw [show WZ.map (Int.castRingHom (ZMod p)) = ⟨0, 0, 0, -(((D * n ^ 2 : ℕ) : ℤ) : ZMod p), 0⟩ by ext <;> simp [WZ, a, WeierstrassCurve.map],
            card_curve_mod_p ((D * n ^ 2 : ℕ) : ℤ) hp2 hpa_nd,
            show (((D * n ^ 2 : ℕ) : ℤ) : ZMod p) = (((D : ℤ) * (n : ℤ) ^ 2 : ℤ) : ZMod p) by push_cast; rfl,
            sum_cubic_twist_sq (p := p) (D : ℤ) (n : ℤ) (by exact_mod_cast hpn)]
          unfold twCoeff cmTw; rw [show jacobiSym (n : ℤ) p = legendreSym p n by simp [jacobiSym, Nat.primeFactorsList_prime hp]]
          rcases (show p % 4 = 1 ∨ p % 4 = 3 by have := hp.eq_two_or_odd; omega) with hp1 | hp3
          · rcases hD with rfl | rfl
            · simp only [ite_true]
              have h4tw := sum_cubic_twist_sq (p := p) 1 2 (fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast h)))
              have hleg2_sq : legendreSym p 2 ^ 2 = 1 := by rw [← chi8_prime_eq_legendre hp2]; unfold chi8; simp [show p % 2 = 1 by omega]
              have hrel : ∑ x : ZMod p, qChar p (x ^ 3 - (4 : ZMod p) * x) = legendreSym p 2 * ∑ x : ZMod p, qChar p (x ^ 3 - x) := by
                simpa [show (((1 : ℤ) * 2 ^ 2 : ℤ) : ZMod p) = (4 : ZMod p) by norm_num] using h4tw
              rw [chi8_prime_eq_legendre hp2, ← ap_E4_eq_cmCoeff hp1, hrel, show ∑ x : ZMod p, qChar p (x ^ 3 - (((1 : ℕ) : ℤ) : ZMod p) * x) =
                ∑ x : ZMod p, qChar p (x ^ 3 - x) by simp]
              linear_combination (legendreSym p n * ∑ x : ZMod p, qChar p (x ^ 3 - x)) * hleg2_sq
            · simp only [show ¬ (4 : ℕ) = 1 by decide, ite_false]
              rw [show ∑ x : ZMod p, qChar p (x ^ 3 - (((4 : ℕ) : ℤ) : ZMod p) * x) = ∑ x : ZMod p, qChar p (x ^ 3 - (4 : ZMod p) * x) by simp,
                ← ap_E4_eq_cmCoeff hp1]; ring
          · rw [sum_cubic_mod_four_eq_three (D : ℤ) hp3, mul_zero, neg_zero, cmCoeff_eq_zero_of_mod_four_ne_one (by omega)]; split_ifs <;> simp
        have hind : ∀ r : ℕ, (v • (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ)).LFunction (p ^ r) = twCoeff D n (p ^ r) := fun r ↦ by
          induction r using Nat.strongRecOn with
          | ind r ih =>
            rcases r with _ | r; · simpa [twCoeff_one] using hgood.1
            rcases r with _ | r; · simpa [hap_eq] using hgood.2.1
            rw [hgood.2.2 r, twCoeff_prime_pow_rec D n hp hp2 hpn r, hap_eq, ih (r + 1) (by omega), ih r (by omega)]
        exact hind (j + 1)
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | m; · rw [twCoeff_zero]; exact ArithmeticFunction.map_zero
    rcases m with _ | m; · rw [twCoeff_one]; exact hmult.map_one
    set M := m + 2; set p := M.minFac; have hp : p.Prime := Nat.minFac_prime (by omega)
    set k := M.factorization p; have hk : 0 < k := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd M)
    set r := M / p ^ k; have hMr : M = p ^ k * r := (Nat.mul_div_cancel' (Nat.ordProj_dvd M p)).symm
    have hcop : Nat.Coprime (p ^ k) r := (Nat.coprime_ordCompl hp (by omega)).pow_left k
    have hr_lt : r < M := by
      have : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'
      have : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hMr; omega
      nlinarith
    rw [hMr, hmult.map_mul_of_coprime hcop, twCoeff_mul_of_coprime D n hcop, hprime_pow p hp k, ih r hr_lt]

end CMHecke

/- Section 3: 2D Poisson summation and twisted theta functional equations -/

section TwistedTheta
open Finset HurwitzZeta
open Real (pi_pos pi_gt_three sq_sqrt)
open scoped Real

lemma crt_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) (F : ℤ → ℂ)
    (hF : ∀ x q : ℤ, F (x + (m : ℤ) * n * q) = F x) :
    ∑ r ∈ Ico (0 : ℤ) ((m : ℤ) * n), F r =
      ∑ a ∈ Ico (0 : ℤ) m, ∑ c ∈ Ico (0 : ℤ) n, F (n * a + m * c) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hmn : (0 : ℤ) < (m : ℤ) * n := mul_pos hm' hn'
  have hcop : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr h
  have hmod : ∀ x : ℤ, F (x % ((m : ℤ) * n)) = F x := fun x ↦ by
    have h1 := hF (x % ((m : ℤ) * n)) (x / ((m : ℤ) * n))
    rw [Int.emod_add_mul_ediv] at h1; exact h1.symm
  rw [← sum_product']
  have hinj : Set.InjOn (fun p : ℤ × ℤ ↦ ((n : ℤ) * p.1 + m * p.2) % ((m : ℤ) * n))
      (Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) n : Finset (ℤ × ℤ)) := by
    rintro ⟨a, c⟩ hp ⟨a', c'⟩ hp' heq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_Ico] at hp hp'
    have hdvd : (m : ℤ) * n ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) := Int.ModEq.dvd heq
    have h1 : (m : ℤ) ∣ a' - a := hcop.dvd_of_dvd_mul_right (by
      rw [show (a' - a) * (n : ℤ) = ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) - m * (c' - c) by ring]
      exact dvd_sub ((dvd_mul_right _ _).trans hdvd) (dvd_mul_right _ _))
    have h1' : (n : ℤ) ∣ c' - c := hcop.symm.dvd_of_dvd_mul_right (by
      rw [show (c' - c) * (m : ℤ) = ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) - n * (a' - a) by ring]
      exact dvd_sub ((dvd_mul_left _ _).trans hdvd) (dvd_mul_right _ _))
    have ea := Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.mpr ⟨by linarith [hp.1.1, hp'.1.2], by linarith [hp.1.2, hp'.1.1]⟩)
    have ec := Int.eq_zero_of_abs_lt_dvd h1' (abs_lt.mpr ⟨by linarith [hp.2.1, hp'.2.2], by linarith [hp.2.2, hp'.2.1]⟩)
    exact Prod.ext (by linarith) (by linarith)
  have himg : (Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) n).image
      (fun p : ℤ × ℤ ↦ ((n : ℤ) * p.1 + m * p.2) % ((m : ℤ) * n)) = Ico (0 : ℤ) ((m : ℤ) * n) := by
    apply eq_of_subset_of_card_le
    · intro r hr; obtain ⟨p, -, rfl⟩ := mem_image.mp hr
      exact mem_Ico.mpr ⟨Int.emod_nonneg _ hmn.ne', Int.emod_lt_of_pos _ hmn⟩
    · rw [card_image_of_injOn hinj, card_product, Int.card_Ico, Int.card_Ico, Int.card_Ico]; simp
  rw [← himg, sum_image hinj]; exact sum_congr rfl fun p _ ↦ hmod _

noncomputable def eM (M : ℕ) (j : ℤ) : ℂ := exp (2 * π * I * j / M)

lemma eM_add (M : ℕ) (i j : ℤ) : eM M (i + j) = eM M i * eM M j := by
  unfold eM; rw [← exp_add]; congr 1; push_cast; ring

lemma eM_add_mul {M : ℕ} (hM : 0 < M) (j q : ℤ) : eM M (j + (M : ℤ) * q) = eM M j := by
  rw [eM_add]; unfold eM
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [show 2 * (π : ℂ) * I * (((M : ℤ) * q : ℤ) : ℂ) / M = (q : ℂ) * (2 * π * I) by push_cast; field_simp,
    exp_int_mul_two_pi_mul_I, mul_one]

lemma eM_scale_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℤ) : eM (m * n) ((n : ℤ) * j) = eM m j := by
  unfold eM; have : (m : ℂ) ≠ 0 := (by exact_mod_cast hm.ne'); have : (n : ℂ) ≠ 0 := (by exact_mod_cast hn.ne')
  congr 1; push_cast; field_simp

lemma eM_scale_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℤ) : eM (m * n) ((m : ℤ) * j) = eM n j := by
  unfold eM; have : (m : ℂ) ≠ 0 := (by exact_mod_cast hm.ne'); have : (n : ℂ) ≠ 0 := (by exact_mod_cast hn.ne')
  congr 1; push_cast; field_simp

noncomputable def F2 (M : ℕ) (f : ℤ → ℤ → ℂ) (k l : ℤ) : ℂ :=
  ∑ r ∈ Ico (0 : ℤ) M, ∑ s ∈ Ico (0 : ℤ) M, f r s * eM M (r * k + s * l)

def Per2 (M : ℕ) (f : ℤ → ℤ → ℂ) : Prop :=
  ∀ a b q : ℤ, f (a + M * q) b = f a b ∧ f a (b + M * q) = f a b

lemma F2_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) {f g : ℤ → ℤ → ℂ}
    (hf : Per2 m f) (hg : Per2 n g) (k l : ℤ) :
    F2 (m * n) (fun a b ↦ f a b * g a b) k l =
      F2 m (fun a b ↦ f (n * a) (n * b)) k l * F2 n (fun a b ↦ g (m * a) (m * b)) k l := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  unfold F2; rw [Nat.cast_mul, crt_sum hm hn h _ fun x q ↦ sum_congr rfl fun s _ ↦ by
    dsimp only
    rw [show (x + (m : ℤ) * n * q) * k + s * l = (x * k + s * l) + ((m * n : ℕ) : ℤ) * (q * k) by push_cast; ring,
      eM_add_mul hmn, show x + (m : ℤ) * n * q = x + m * (n * q) by ring, (hf x s (n * q)).1,
      show x + (m : ℤ) * (n * q) = x + n * (m * q) by ring, (hg x s (m * q)).1]]
  have step : ∀ a c : ℤ, ∑ s ∈ Ico (0 : ℤ) ((m : ℤ) * n),
      f (n * a + m * c) s * g (n * a + m * c) s * eM (m * n) ((n * a + m * c) * k + s * l) =
      ∑ a' ∈ Ico (0 : ℤ) m, ∑ c' ∈ Ico (0 : ℤ) n,
        (f (n * a) (n * a') * eM m (a * k + a' * l)) * (g (m * c) (m * c') * eM n (c * k + c' * l)) := fun a c ↦ by
    rw [crt_sum hm hn h _ fun x q ↦ by
      rw [show ((n : ℤ) * a + m * c) * k + (x + (m : ℤ) * n * q) * l =
          (((n : ℤ) * a + m * c) * k + x * l) + ((m * n : ℕ) : ℤ) * (q * l) by push_cast; ring,
        eM_add_mul hmn, show x + (m : ℤ) * n * q = x + m * (n * q) by ring, (hf _ x (n * q)).2,
        show x + (m : ℤ) * (n * q) = x + n * (m * q) by ring, (hg _ x (m * q)).2]]
    refine sum_congr rfl fun a' _ ↦ sum_congr rfl fun c' _ ↦ ?_
    rw [(hf _ _ c).1, (hf _ _ c').2, show (n : ℤ) * a + m * c = m * c + n * a by ring,
      show (n : ℤ) * a' + m * c' = m * c' + n * a' by ring, (hg _ _ a).1, (hg _ _ a').2,
      show (m * c + n * a) * k + (m * c' + n * a') * l = (n : ℤ) * (a * k + a' * l) + (m : ℤ) * (c * k + c' * l) by ring,
      eM_add, eM_scale_right hm hn, eM_scale_left hm hn]; ring
  rw [sum_congr rfl fun a _ ↦ sum_congr rfl fun c _ ↦ step a c, sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm, sum_mul]; refine sum_congr rfl fun a' _ ↦ ?_
  rw [mul_sum]; refine sum_congr rfl fun c _ ↦ ?_; rw [mul_sum]

noncomputable def chiC (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

noncomputable def Gsum (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (chiC p) ZMod.stdAddChar

lemma chiC_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : chiC p ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr
    (quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n]))

lemma chiC_sq {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) : chiC p x * chiC p x = 1 := by
  rw [← map_mul, ← pow_two]; unfold chiC; rw [MulChar.ringHomComp_apply, quadraticChar_sq_one' hx]; simp

lemma Gsum_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : Gsum p ^ 2 = chiC p (-1) * p := by
  have h := gaussSum_sq (chiC_ne_one hp2) ((quadraticChar_isQuadratic (ZMod p)).comp _) (ZMod.isPrimitive_stdAddChar p); rwa [ZMod.card] at h

lemma Gsum_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : Gsum p ≠ 0 := fun h ↦ by
  have h1 := Gsum_sq hp2; rw [h, zero_pow two_ne_zero] at h1
  have h2 : chiC p (-1) * chiC p (-1) * (p : ℂ) = 0 := by rw [mul_assoc, ← h1, mul_zero]
  rw [chiC_sq (neg_ne_zero.mpr one_ne_zero), one_mul] at h2
  exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero h2

lemma chiC_mul_Gsum {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : ZMod p) :
    ∑ t : ZMod p, chiC p t * ZMod.stdAddChar (t * x) = chiC p x * Gsum p := by
  by_cases hx : x = 0
  · subst hx; simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, MulChar.map_zero, zero_mul]
    exact MulChar.sum_eq_zero_of_ne_one (chiC_ne_one hp2)
  · have h := gaussSum_mulShift (chiC p) ZMod.stdAddChar (Units.mk0 x hx)
    rw [Units.val_mk0] at h
    have h2 : gaussSum (chiC p) (AddChar.mulShift ZMod.stdAddChar x) =
        ∑ t : ZMod p, chiC p t * ZMod.stdAddChar (t * x) :=
      sum_congr rfl fun t _ ↦ by rw [AddChar.mulShift_apply, mul_comm x t]
    rw [← h2, Gsum, ← h, ← mul_assoc, chiC_sq hx, one_mul]

lemma sum_sq_stdAddChar {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) :
    ∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2) : ℂ) = chiC p t * Gsum p := by
  classical
  have h2 : ∀ x : ZMod p, ∑ a ∈ univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
      (ZMod.stdAddChar (t * a ^ 2) : ℂ) = chiC p x * ZMod.stdAddChar (x * t) + ZMod.stdAddChar (x * t) := fun x ↦ by
    rw [sum_congr rfl fun a ha ↦ by rw [(mem_filter.mp ha).2, mul_comm], sum_const, nsmul_eq_mul]
    have h4 := quadraticChar_card_sqrts (by rwa [ZMod.ringChar_zmod_n] : ringChar (ZMod p) ≠ 2) x
    rw [show ({a : ZMod p | a ^ 2 = x}.toFinset) = univ.filter (fun a : ZMod p ↦ a ^ 2 = x) by ext; simp] at h4
    have h6 : (((univ.filter (fun a : ZMod p ↦ a ^ 2 = x)).card : ℕ) : ℂ) = chiC p x + 1 := by
      have h7 := congrArg (Int.cast : ℤ → ℂ) h4; push_cast at h7; unfold chiC; rw [MulChar.ringHomComp_apply, h7]; simp
    rw [h6]; ring
  rw [← sum_fiberwise univ (fun a : ZMod p ↦ a ^ 2), sum_congr rfl fun x _ ↦ h2 x, sum_add_distrib,
    chiC_mul_Gsum hp2 t, AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar p), if_neg ht, Nat.cast_zero, add_zero]

lemma gauss_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (u v : ZMod p) :
    ∑ a : ZMod p, ∑ b : ZMod p, chiC p (a ^ 2 + b ^ 2) * ZMod.stdAddChar (a * u + b * v) =
      p * chiC p (u ^ 2 + v ^ 2) := by
  have h2 : (2 : ZMod p) ≠ 0 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)))
  have h4 : (4 : ZMod p) ≠ 0 := by rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  let ψ : ZMod p → ℂ := fun x ↦ ZMod.stdAddChar x
  have hquad : ∀ {t : ZMod p}, t ≠ 0 → ∀ w : ZMod p,
      ∑ a : ZMod p, ψ (t * a ^ 2 + a * w) = ψ (-(w ^ 2 / (4 * t))) * (chiC p t * Gsum p) := fun {t} ht w ↦ by
    calc ∑ a : ZMod p, ψ (t * a ^ 2 + a * w)
        = ∑ a : ZMod p, ψ (-(w ^ 2 / (4 * t))) * ψ (t * (Equiv.addRight (w / (2 * t)) a) ^ 2) :=
          sum_congr rfl fun a _ ↦ by
            dsimp only [ψ]; rw [← AddChar.map_add_eq_mul]; congr 1; simp only [Equiv.coe_addRight]; field_simp; ring
      _ = ∑ a : ZMod p, ψ (-(w ^ 2 / (4 * t))) * ψ (t * a ^ 2) :=
          Equiv.sum_comp (Equiv.addRight (w / (2 * t))) (fun a ↦ ψ (-(w ^ 2 / (4 * t))) * ψ (t * a ^ 2))
      _ = _ := by rw [← mul_sum, sum_sq_stdAddChar hp2 ht]
  apply mul_left_cancel₀ (Gsum_ne_zero hp2)
  have h1 : Gsum p * ∑ a : ZMod p, ∑ b : ZMod p, chiC p (a ^ 2 + b ^ 2) * ψ (a * u + b * v) =
      ∑ t : ZMod p, chiC p t * ((∑ a : ZMod p, ψ (t * a ^ 2 + a * u)) * ∑ b : ZMod p, ψ (t * b ^ 2 + b * v)) := by
    rw [mul_sum]
    have e1 : ∀ a : ZMod p, Gsum p * ∑ b : ZMod p, chiC p (a ^ 2 + b ^ 2) * ψ (a * u + b * v) =
        ∑ t : ZMod p, ∑ b : ZMod p, chiC p t * (ψ (t * a ^ 2 + a * u) * ψ (t * b ^ 2 + b * v)) := fun a ↦ by
      rw [mul_sum, sum_comm]; refine sum_congr rfl fun b _ ↦ ?_
      rw [← mul_assoc, mul_comm (Gsum p), ← chiC_mul_Gsum hp2, sum_mul]
      refine sum_congr rfl fun t _ ↦ ?_
      dsimp only [ψ]; rw [mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 2; ring
    rw [sum_congr rfl fun a _ ↦ e1 a, sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [sum_mul_sum, mul_sum]; exact sum_congr rfl fun a _ ↦ (mul_sum _ _ _).symm
  have h3 : ∀ t : ZMod p, chiC p t * ((∑ a : ZMod p, ψ (t * a ^ 2 + a * u)) * ∑ b : ZMod p, ψ (t * b ^ 2 + b * v)) =
      Gsum p ^ 2 * (chiC p t * ψ (-((u ^ 2 + v ^ 2) / (4 * t)))) := fun t ↦ by
    by_cases ht : t = 0
    · simp [ht, MulChar.map_zero]
    · rw [hquad ht u, hquad ht v, show -((u ^ 2 + v ^ 2) / (4 * t)) = -(u ^ 2 / (4 * t)) + -(v ^ 2 / (4 * t)) by ring]
      dsimp only [ψ]; rw [AddChar.map_add_eq_mul]
      linear_combination (Gsum p ^ 2 * chiC p t * ψ (-(u ^ 2 / (4 * t))) * ψ (-(v ^ 2 / (4 * t)))) * chiC_sq ht
  have hinv : Function.Involutive (fun t : ZMod p ↦ -(4 * t)⁻¹) := fun t ↦ by
    by_cases ht : t = 0 <;> [simp [ht]; (simp only; field_simp)]
  have h5 : ∀ t : ZMod p, chiC p (-(4 * t)⁻¹) * ψ (-((u ^ 2 + v ^ 2) / (4 * -(4 * t)⁻¹))) =
      chiC p (-1) * (chiC p t * ψ (t * (u ^ 2 + v ^ 2))) := fun t ↦ by
    by_cases ht : t = 0
    · simp [ht, MulChar.map_zero]
    · have h4t : (4 * t : ZMod p) ≠ 0 := mul_ne_zero h4 ht
      have e4 : chiC p ((4 * t)⁻¹) = chiC p (4 * t) := by
        have e5 : chiC p ((4 * t)⁻¹) * chiC p (4 * t) = 1 := by rw [← map_mul, inv_mul_cancel₀ h4t, map_one]
        linear_combination chiC p (4 * t) * e5 - chiC p ((4 * t)⁻¹) * chiC_sq h4t
      have e7 : chiC p (4 * t) = chiC p t := by
        rw [show (4 * t : ZMod p) = 2 * 2 * t by ring, map_mul, map_mul, chiC_sq h2, one_mul]
      rw [show -((u ^ 2 + v ^ 2) / (4 * -(4 * t)⁻¹)) = t * (u ^ 2 + v ^ 2) by field_simp,
        show -(4 * t)⁻¹ = (-1) * (4 * t)⁻¹ by ring, map_mul, e4, e7, mul_assoc]
  have h6 : ∑ t : ZMod p, chiC p t * ψ (-((u ^ 2 + v ^ 2) / (4 * t))) =
      chiC p (-1) * (chiC p (u ^ 2 + v ^ 2) * Gsum p) := by
    rw [← Fintype.sum_bijective _ hinv.bijective _ _ (fun t ↦ (h5 t).symm), ← mul_sum, chiC_mul_Gsum hp2]
  rw [h1, sum_congr rfl fun t _ ↦ h3 t, ← mul_sum, h6]
  linear_combination (chiC p (-1) * chiC p (u ^ 2 + v ^ 2) * Gsum p) * Gsum_sq hp2 +
    ((p : ℂ) * chiC p (u ^ 2 + v ^ 2) * Gsum p) * chiC_sq (p := p) (neg_ne_zero.mpr one_ne_zero)

noncomputable def J2 (n : ℕ) (a b : ℤ) : ℂ := ((jacobiSym (a ^ 2 + b ^ 2) n : ℤ) : ℂ)

lemma J2_per (m : ℕ) : Per2 m (J2 m) := fun a b q ↦ by
  unfold J2; constructor <;> (congr 1; rw [jacobiSym.mod_left _ m, jacobiSym.mod_left (a ^ 2 + b ^ 2) m]; congr 1)
  · rw [show (a + (m : ℤ) * q) ^ 2 + b ^ 2 = (a ^ 2 + b ^ 2) + m * (2 * a * q + m * q ^ 2) by ring, Int.add_mul_emod_self_left]
  · rw [show a ^ 2 + (b + (m : ℤ) * q) ^ 2 = (a ^ 2 + b ^ 2) + m * (2 * b * q + m * q ^ 2) by ring, Int.add_mul_emod_self_left]

lemma J2_scale {m k : ℕ} (h : Nat.Coprime m k) (a b : ℤ) : J2 k (m * a) (m * b) = J2 k a b := by
  unfold J2; congr 1
  rw [show ((m : ℤ) * a) ^ 2 + (m * b) ^ 2 = (m : ℤ) ^ 2 * (a ^ 2 + b ^ 2) by ring,
    jacobiSym.mul_left, jacobiSym.sq_one' (by rwa [Int.gcd_natCast_natCast]), one_mul]

lemma gauss_odd_sqfree (n : ℕ) (hodd : Odd n) (hsq : Squarefree n) (u v : ℤ) :
    F2 n (J2 n) u v = n * J2 n u v := by
  have hIco : ∀ (N : ℕ) [NeZero N] (H : ZMod N → ℂ), ∑ r ∈ Ico (0 : ℤ) N, H (r : ZMod N) = ∑ x : ZMod N, H x := fun N _ H ↦
    sum_bij' (fun r _ ↦ (r : ZMod N)) (fun x _ ↦ (x.val : ℤ)) (fun _ _ ↦ mem_univ _)
      (fun x _ ↦ mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt x⟩)
      (fun r hr ↦ by rw [mem_Ico] at hr; rw [ZMod.val_intCast, Int.emod_eq_of_lt hr.1 hr.2])
      (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    obtain rfl : k = 1 := ((Nat.squarefree_pow_iff hp.ne_one hk.ne').mp hsq).2
    rw [pow_one] at hodd ⊢
    have hp2 : p ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
    have : Fact p.Prime := ⟨hp⟩
    have hJ : ∀ a b : ℤ, J2 p a b = chiC p ((a : ZMod p) ^ 2 + (b : ZMod p) ^ 2) := fun a b ↦ by
      unfold J2 chiC; rw [MulChar.ringHomComp_apply, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]; push_cast; rfl
    unfold F2; rw [hJ u v, ← gauss_zmod hp2 (u : ZMod p) (v : ZMod p), ← hIco p]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← hIco p]; refine sum_congr rfl fun s _ ↦ ?_
    rw [hJ, show eM p (r * u + s * v) = ZMod.stdAddChar (((r * u + s * v : ℤ) : ZMod p)) from (ZMod.stdAddChar_coe _).symm]
    push_cast; rfl
  | zero => exact absurd hodd (by decide)
  | one => unfold F2 J2 eM; rw [show Ico (0 : ℤ) ((1 : ℕ) : ℤ) = {0} by decide]; simp
  | coprime a b ha hb hab iha ihb =>
    have : NeZero a := ⟨by omega⟩; have : NeZero b := ⟨by omega⟩
    have e1 : J2 (a * b) = fun x y ↦ J2 a x y * J2 b x y := funext fun x ↦ funext fun y ↦ by
      unfold J2; rw [jacobiSym.mul_right]; push_cast; rfl
    rw [e1, F2_mul (by omega) (by omega) hab (J2_per a) (J2_per b),
      show (fun x y : ℤ ↦ J2 a (b * x) (b * y)) = J2 a from funext fun x ↦ funext fun y ↦ J2_scale hab.symm x y,
      show (fun x y : ℤ ↦ J2 b (a * x) (a * y)) = J2 b from funext fun x ↦ funext fun y ↦ J2_scale hab x y,
      iha (Nat.odd_mul.mp hodd).1 hsq.of_mul_left, ihb (Nat.odd_mul.mp hodd).2 hsq.of_mul_right]
    dsimp only; push_cast; ring

def IsPer2 (M : ℕ) (φ : ℤ → ℤ → ℤ) : Prop :=
  ∀ a b : ℤ, φ (a + M) b = φ a b ∧ φ a (b + M) = φ a b

lemma isPer2_emod {M : ℕ} {φ : ℤ → ℤ → ℤ} (h : IsPer2 M φ) (a b : ℤ) :
    φ (a % (M : ℤ)) (b % (M : ℤ)) = φ a b := by
  have step : ∀ (g : ℤ → ℤ), (∀ x, g (x + M) = g x) → ∀ x k : ℤ, g (x + k * M) = g x := fun g hg x k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => rw [← ih, ← hg (x + i * M)]; congr 1; ring
    | pred i ih => rw [← ih, ← hg (x + (-(i : ℤ) - 1) * M)]; congr 1; ring
  rw [show a % (M : ℤ) = a + (-(a / M)) * M by linarith [Int.emod_add_mul_ediv a M],
    show b % (M : ℤ) = b + (-(b / M)) * M by linarith [Int.emod_add_mul_ediv b M],
    step (φ _) (fun y ↦ (h _ y).2), step (fun x ↦ φ x b) (fun x ↦ (h x b).1)]

def latFiber (m : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(m : ℤ)) m ×ˢ Icc (-(m : ℤ)) m).filter (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = m)

lemma mem_latFiber {m : ℕ} {v : ℤ × ℤ} : v ∈ latFiber m ↔ v.1 ^ 2 + v.2 ^ 2 = m := by
  simp only [latFiber, mem_filter, mem_product, mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have h1 : v.1 ^ 2 ≤ m := by nlinarith [sq_nonneg v.2]
  have h2 : v.2 ^ 2 ≤ m := by nlinarith [sq_nonneg v.1]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [Int.le_self_sq v.1, Int.le_self_sq (-v.1),
    Int.le_self_sq v.2, Int.le_self_sq (-v.2), neg_sq v.1, neg_sq v.2]

def latCoeff (φ : ℤ → ℤ → ℤ) (m : ℕ) : ℤ := ∑ v ∈ latFiber m, φ v.1 v.2 * v.1

noncomputable def thetaG (M : ℕ) (φ : ℤ → ℤ → ℤ) (t : ℝ) : ℝ :=
  ∑ r ∈ Ico (0 : ℤ) M, ∑ s ∈ Ico (0 : ℤ) M,
    (φ r s : ℝ) * (((M : ℝ) * oddKernel (((r : ℝ) / M : ℝ) : UnitAddCircle) ((M : ℝ) ^ 2 * t)) *
      evenKernel (((s : ℝ) / M : ℝ) : UnitAddCircle) ((M : ℝ) ^ 2 * t))

lemma hasSum_latW {M : ℕ} (hM : 0 < M) {φ : ℤ → ℤ → ℤ} (hφ : IsPer2 M φ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : ℤ × ℤ ↦ ((φ x.1 x.2 * x.1 : ℤ) : ℝ) * Real.exp (-π * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t))
      (thetaG M φ t) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  let tA : ℤ → ℤ → ℝ := fun r a ↦ if a % (M : ℤ) = r then (a : ℝ) * Real.exp (-π * (a : ℝ) ^ 2 * t) else 0
  let tB : ℤ → ℤ → ℝ := fun s b ↦ if b % (M : ℤ) = s then Real.exp (-π * (b : ℝ) ^ 2 * t) else 0
  have hinj : ∀ r : ℤ, Function.Injective (fun n : ℤ ↦ (M : ℤ) * n + r) := fun r a b hab ↦ mul_left_cancel₀ hMz (by linarith)
  have hne : ∀ r a : ℤ, a ∉ Set.range (fun n : ℤ ↦ (M : ℤ) * n + r) → ¬ a % (M : ℤ) = r :=
    fun r a ha h4 ↦ ha ⟨a / M, by rw [← h4]; exact Int.mul_ediv_add_emod a M⟩
  have hA : ∀ r ∈ Ico (0 : ℤ) M, HasSum (tA r)
      ((M : ℝ) * oddKernel (((r : ℝ) / M : ℝ) : UnitAddCircle) ((M : ℝ) ^ 2 * t)) := fun r hr ↦ by
    rw [mem_Ico] at hr
    have h := (hasSum_int_oddKernel ((r : ℝ) / M) (x := (M : ℝ) ^ 2 * t) (by positivity)).mul_left (M : ℝ)
    refine ((hinj r).hasSum_iff (f := tA r) fun a ha ↦ if_neg (hne r a ha)).mp (h.congr_fun fun n ↦ ?_)
    simp only [Function.comp, tA, Int.add_comm ((M : ℤ) * n) r, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt hr.1 hr.2, if_true]; push_cast
    have e1 : (M : ℝ) * ((n : ℝ) + (r : ℝ) / M) = r + M * n := by field_simp; ring
    rw [show -π * ((n : ℝ) + (r : ℝ) / M) ^ 2 * ((M : ℝ) ^ 2 * t) = -π * (r + M * n) ^ 2 * t by rw [← e1]; ring,
      ← mul_assoc, e1]
  have hB : ∀ s ∈ Ico (0 : ℤ) M, HasSum (tB s)
      (evenKernel (((s : ℝ) / M : ℝ) : UnitAddCircle) ((M : ℝ) ^ 2 * t)) := fun s hs ↦ by
    rw [mem_Ico] at hs
    have h := hasSum_int_evenKernel ((s : ℝ) / M) (t := (M : ℝ) ^ 2 * t) (by positivity)
    refine ((hinj s).hasSum_iff (f := tB s) fun b hb ↦ if_neg (hne s b hb)).mp (h.congr_fun fun n ↦ ?_)
    simp only [Function.comp, tB, Int.add_comm ((M : ℤ) * n) s, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt hs.1 hs.2, if_true]; push_cast
    have e1 : (M : ℝ) * ((n : ℝ) + (s : ℝ) / M) = s + M * n := by field_simp; ring
    rw [show -π * ((n : ℝ) + (s : ℝ) / M) ^ 2 * ((M : ℝ) ^ 2 * t) = -π * (s + M * n) ^ 2 * t by rw [← e1]; ring]
  have hsum : HasSum (fun x : ℤ × ℤ ↦ ∑ r ∈ Ico (0 : ℤ) M, ∑ s ∈ Ico (0 : ℤ) M,
      (φ r s : ℝ) * (tA r x.1 * tB s x.2)) (thetaG M φ t) :=
    hasSum_sum fun r hr ↦ hasSum_sum fun s hs ↦
      ((hA r hr).mul (hB s hs) (summable_mul_of_summable_norm (hA r hr).summable.norm (hB s hs).summable.norm)).mul_left _
  refine hsum.congr_fun fun x ↦ ?_
  have hMpos : (0 : ℤ) < M := by exact_mod_cast hM
  have hmem : ∀ a : ℤ, a % (M : ℤ) ∈ Ico (0 : ℤ) M := fun a ↦ mem_Ico.mpr ⟨Int.emod_nonneg _ hMpos.ne', Int.emod_lt_of_pos _ hMpos⟩
  rw [sum_eq_single_of_mem _ (hmem x.1), sum_eq_single_of_mem _ (hmem x.2)]
  · simp only [tA, tB, if_true, isPer2_emod hφ]
    rw [show -π * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t = -π * (x.1 : ℝ) ^ 2 * t + -π * (x.2 : ℝ) ^ 2 * t by ring,
      Real.exp_add]; push_cast; ring
  · intro s _ hs; simp only [tB, if_neg (Ne.symm hs), mul_zero]
  · intro r _ hr; exact sum_eq_zero fun s _ ↦ by simp only [tA, if_neg (Ne.symm hr), zero_mul, mul_zero]

lemma hasSum_thetaG {M : ℕ} (hM : 0 < M) {φ : ℤ → ℤ → ℤ} (hφ : IsPer2 M φ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ (latCoeff φ m : ℝ) * Real.exp (-π * m * t)) (thetaG M φ t) := by
  let W : ℤ × ℤ → ℝ := fun x ↦ ((φ x.1 x.2 * x.1 : ℤ) : ℝ) * Real.exp (-π * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t)
  refine ((hasSum_latW hM hφ ht).tsum_fiberwise (fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat)).congr_fun fun n ↦ ?_
  change _ = ∑' b : (fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat) ⁻¹' {n}, W b
  rw [_root_.tsum_subtype _ W, tsum_eq_sum (s := latFiber n)]
  · rw [latCoeff, Int.cast_sum, sum_mul]
    refine sum_congr rfl fun v hv ↦ ?_
    have hv' := mem_latFiber.mp hv
    rw [Set.indicator_of_mem (by simp [hv'])]
    dsimp only [W]; rw [show (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 = n by exact_mod_cast hv']
  · intro v hv
    by_cases hmem : v ∈ (fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat) ⁻¹' {n}
    · exfalso; simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmem
      have : 0 ≤ v.1 ^ 2 + v.2 ^ 2 := by positivity
      exact hv (mem_latFiber.mpr (by omega))
    · exact Set.indicator_of_notMem hmem _

noncomputable def T2 (M : ℕ) (φ : ℤ → ℤ → ℤ) (k l : ℤ) : ℝ :=
  ∑ r ∈ Ico (0 : ℤ) M, ∑ s ∈ Ico (0 : ℤ) M,
    (φ r s : ℝ) * (Real.sin (2 * π * ((r : ℝ) / M) * k) * Real.cos (2 * π * ((s : ℝ) / M) * l))

lemma hasSum_inv {M : ℕ} (hM : 0 < M) (φ : ℤ → ℤ → ℤ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : ℤ × ℤ ↦ T2 M φ p.1 p.2 * (p.1 : ℝ) *
        Real.exp (-π * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * (1 / ((M : ℝ) ^ 2 * t))))
      ((M : ℝ) ^ 3 * t ^ 2 * thetaG M φ t) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hx : 0 < (M : ℝ) ^ 2 * t := by positivity
  set y : ℝ := 1 / ((M : ℝ) ^ 2 * t) with hydef
  have hy : 0 < y := by positivity
  have hSin : ∀ a : ℝ, HasSum (fun k : ℤ ↦ (k : ℝ) * Real.sin (2 * π * a * k) * Real.exp (-π * (k : ℝ) ^ 2 * y))
      (sinKernel (a : UnitAddCircle) y) := fun a ↦ by
    have h := ((hasSum_iff _ _).mp (hasSum_int_sinKernel a hy)).1; rw [ofReal_re] at h
    refine h.congr_fun fun k ↦ ?_
    rw [show 2 * (π : ℂ) * I * a * k = ((2 * π * a * k : ℝ) : ℂ) * I by push_cast; ring,
      exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    simp only [mul_re, mul_im, neg_re, neg_im, I_re, I_im, add_re, add_im, ofReal_re, ofReal_im, intCast_re, intCast_im]; ring
  have hCos : ∀ a : ℝ, HasSum (fun l : ℤ ↦ Real.cos (2 * π * a * l) * Real.exp (-π * (l : ℝ) ^ 2 * y))
      (cosKernel (a : UnitAddCircle) y) := fun a ↦ by
    have h := ((hasSum_iff _ _).mp (hasSum_int_cosKernel a hy)).1; rw [ofReal_re] at h
    refine h.congr_fun fun l ↦ ?_
    rw [show 2 * (π : ℂ) * I * a * l = ((2 * π * a * l : ℝ) : ℂ) * I by push_cast; ring,
      exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    simp only [mul_re, mul_im, I_re, I_im, add_re, add_im, ofReal_re, ofReal_im]; ring
  have hsum : HasSum (fun p : ℤ × ℤ ↦ ∑ r ∈ Ico (0 : ℤ) M, ∑ s ∈ Ico (0 : ℤ) M,
      (φ r s : ℝ) * (((p.1 : ℝ) * Real.sin (2 * π * ((r : ℝ) / M) * p.1) * Real.exp (-π * (p.1 : ℝ) ^ 2 * y)) *
        (Real.cos (2 * π * ((s : ℝ) / M) * p.2) * Real.exp (-π * (p.2 : ℝ) ^ 2 * y))))
      (∑ r ∈ Ico (0 : ℤ) M, ∑ s ∈ Ico (0 : ℤ) M,
        (φ r s : ℝ) * (sinKernel (((r : ℝ) / M : ℝ) : UnitAddCircle) y * cosKernel (((s : ℝ) / M : ℝ) : UnitAddCircle) y)) :=
    hasSum_sum fun r _ ↦ hasSum_sum fun s _ ↦
      ((hSin ((r : ℝ) / M)).mul (hCos ((s : ℝ) / M)) (summable_mul_of_summable_norm (hSin _).summable.norm (hCos _).summable.norm)).mul_left _
  have hval : (∑ r ∈ Ico (0 : ℤ) M, ∑ s ∈ Ico (0 : ℤ) M,
        (φ r s : ℝ) * (sinKernel (((r : ℝ) / M : ℝ) : UnitAddCircle) y * cosKernel (((s : ℝ) / M : ℝ) : UnitAddCircle) y)) =
      (M : ℝ) ^ 3 * t ^ 2 * thetaG M φ t := by
    unfold thetaG; rw [mul_sum]; refine sum_congr rfl fun r _ ↦ ?_
    rw [mul_sum]; refine sum_congr rfl fun s _ ↦ ?_
    rw [oddKernel_functional_equation, evenKernel_functional_equation]
    have h1 : ((M : ℝ) ^ 2 * t) ^ (3 / 2 : ℝ) * ((M : ℝ) ^ 2 * t) ^ (1 / 2 : ℝ) = ((M : ℝ) ^ 2 * t) ^ 2 := by
      rw [← Real.rpow_add hx, ← Real.rpow_two]; norm_num
    have := Real.rpow_pos_of_pos hx (3 / 2 : ℝ); have := Real.rpow_pos_of_pos hx (1 / 2 : ℝ)
    rw [← hydef]; field_simp
    linear_combination ((φ r s : ℝ) * sinKernel (((r : ℝ) / M : ℝ) : UnitAddCircle) y *
      cosKernel (((s : ℝ) / M : ℝ) : UnitAddCircle) y) * h1
  rw [← hval]; refine hsum.congr_fun fun p ↦ ?_
  unfold T2; rw [sum_mul, sum_mul]; refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_mul, sum_mul]; refine sum_congr rfl fun s _ ↦ ?_
  rw [show -π * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * y = -π * (p.1 : ℝ) ^ 2 * y + -π * (p.2 : ℝ) ^ 2 * y by ring,
    Real.exp_add]; ring

lemma T2_eq_im (M : ℕ) (φ : ℤ → ℤ → ℤ) (k l : ℤ) :
    T2 M φ k l = ((F2 M (fun a b ↦ ((φ a b : ℤ) : ℂ)) k l).im + (F2 M (fun a b ↦ ((φ a b : ℤ) : ℂ)) k (-l)).im) / 2 := by
  have him : ∀ l' : ℤ, (F2 M (fun a b ↦ ((φ a b : ℤ) : ℂ)) k l').im =
      ∑ r ∈ Ico (0 : ℤ) M, ∑ s ∈ Ico (0 : ℤ) M,
        (φ r s : ℝ) * Real.sin (2 * π * ((r : ℝ) / M) * k + 2 * π * ((s : ℝ) / M) * l') := fun l' ↦ by
    unfold F2; rw [im_sum]; refine sum_congr rfl fun r _ ↦ ?_
    rw [im_sum]; refine sum_congr rfl fun s _ ↦ ?_
    show (((φ r s : ℤ) : ℂ) * eM M (r * k + s * l')).im = _
    rw [show ((φ r s : ℤ) : ℂ) = (((φ r s : ℤ) : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul]; unfold eM
    rw [show 2 * (π : ℂ) * I * ((r * k + s * l' : ℤ) : ℂ) / M =
        ((2 * π * ((r : ℝ) / M) * k + 2 * π * ((s : ℝ) / M) * l' : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_im]
  rw [him l, him (-l), ← sum_add_distrib]; unfold T2; rw [sum_div]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← sum_add_distrib, sum_div]; refine sum_congr rfl fun s _ ↦ ?_
  rw [show 2 * π * ((s : ℝ) / M) * ((-l : ℤ) : ℝ) = -(2 * π * ((s : ℝ) / M) * l) by push_cast; ring,
    Real.sin_add, Real.sin_add, Real.sin_neg, Real.cos_neg]; ring

def s4 (j : ℤ) : ℤ := if j % 4 = 1 then 1 else if j % 4 = 3 then -1 else 0
def c4 (j : ℤ) : ℤ := if j % 4 = 0 then 1 else if j % 4 = 2 then -1 else 0
def al4 (a : ℤ) : ℤ := if a % 4 = 1 then 1 else 0
def be4 (b : ℤ) : ℤ := if b % 2 = 0 then 1 else 0
def bo4 (b : ℤ) : ℤ := if b % 4 = 0 then 1 else if b % 4 = 2 then -1 else 0
def phiTw (β : ℤ → ℤ) (n : ℕ) (a b : ℤ) : ℤ := al4 a * β b * jacobiSym (a ^ 2 + b ^ 2) n

lemma sum_Ico4 (f : ℤ → ℤ) : ∑ s ∈ Ico (0 : ℤ) ((4 : ℕ) : ℤ), f s = f 0 + f 1 + f 2 + f 3 := by
  rw [show Ico (0 : ℤ) ((4 : ℕ) : ℤ) = {0, 1, 2, 3} by decide]
  simp only [sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ)),
    sum_insert (by decide : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
    sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)), sum_singleton]; ring

lemma s4_sq {n : ℕ} (hodd : Odd n) : (s4 n : ℝ) * (s4 n : ℝ) = 1 := by
  obtain ⟨c, hc⟩ := hodd; unfold s4
  rcases (show (n : ℤ) % 4 = 1 ∨ (n : ℤ) % 4 = 3 by omega) with h | h <;>
    [rw [if_pos h]; (rw [if_neg (by omega), if_pos h])] <;> norm_num

lemma sin_quarter (j : ℤ) : Real.sin (π / 2 * j) = (s4 j : ℝ) := by
  have hq : π / 2 * (j : ℝ) = π / 2 * ((j % 4 : ℤ) : ℝ) + ((j / 4 : ℤ) : ℝ) * (2 * π) := by
    have : (j : ℝ) = 4 * ((j / 4 : ℤ) : ℝ) + ((j % 4 : ℤ) : ℝ) := by exact_mod_cast (show j = 4 * (j / 4) + j % 4 by omega)
    rw [this]; ring
  rw [hq, Real.sin_add_int_mul_two_pi]; unfold s4
  have h0 : 0 ≤ j % 4 := by omega
  have h4 : j % 4 < 4 := by omega
  generalize j % 4 = r at h0 h4 ⊢
  interval_cases r <;> simp [show π / 2 * 3 = π / 2 + π by ring, Real.sin_add_pi]

lemma cos_quarter (j : ℤ) : Real.cos (π / 2 * j) = (c4 j : ℝ) := by
  have hq : π / 2 * (j : ℝ) = π / 2 * ((j % 4 : ℤ) : ℝ) + ((j / 4 : ℤ) : ℝ) * (2 * π) := by
    have : (j : ℝ) = 4 * ((j / 4 : ℤ) : ℝ) + ((j % 4 : ℤ) : ℝ) := by exact_mod_cast (show j = 4 * (j / 4) + j % 4 by omega)
    rw [this]; ring
  rw [hq, Real.cos_add_int_mul_two_pi]; unfold c4
  have h0 : 0 ≤ j % 4 := by omega
  have h4 : j % 4 < 4 := by omega
  generalize j % 4 = r at h0 h4 ⊢
  interval_cases r <;> simp [show π / 2 * 3 = π / 2 + π by ring, Real.cos_add_pi]

lemma T2_phi {n : ℕ} (hodd : Odd n) (hsq : Squarefree n) (β : ℤ → ℤ)
    (hβ : ∀ b q : ℤ, β (b + 4 * q) = β b) (k l : ℤ) :
    T2 (4 * n) (phiTw β n) k l =
      n * (jacobiSym (k ^ 2 + l ^ 2) n : ℝ) * ((s4 n : ℝ) * (s4 k : ℝ) *
        ((∑ s ∈ Ico (0 : ℤ) ((4 : ℕ) : ℤ), β (n * s) * c4 (s * l) : ℤ) : ℝ)) := by
  have hcop : Nat.Coprime 4 n := (Nat.coprime_two_left.mpr hodd).pow_left 2
  have hper : Per2 4 (fun a b ↦ ((al4 a * β b : ℤ) : ℂ)) := fun a b q ↦
    ⟨by dsimp only; rw [show al4 (a + ((4 : ℕ) : ℤ) * q) = al4 a by unfold al4; rw [Nat.cast_ofNat, show (a + 4 * q) % 4 = a % 4 by omega]],
     by dsimp only; rw [Nat.cast_ofNat, hβ b q]⟩
  have key : ∀ l' : ℤ, F2 (4 * n) (fun a b ↦ ((phiTw β n a b : ℤ) : ℂ)) k l' =
      F2 4 (fun a b ↦ ((al4 (n * a) * β (n * b) : ℤ) : ℂ)) k l' * (((n * (jacobiSym (k ^ 2 + l' ^ 2) n : ℝ) : ℝ)) : ℂ) := fun l' ↦ by
    have e1 : (fun a b ↦ ((phiTw β n a b : ℤ) : ℂ)) = fun a b ↦ ((al4 a * β b : ℤ) : ℂ) * J2 n a b :=
      funext fun a ↦ funext fun b ↦ by unfold phiTw J2; push_cast; rfl
    rw [e1, F2_mul (by norm_num) hodd.pos hcop hper (J2_per n),
      show (fun a b : ℤ ↦ J2 n (((4 : ℕ) : ℤ) * a) (((4 : ℕ) : ℤ) * b)) = J2 n from funext fun a ↦ funext fun b ↦ J2_scale hcop a b,
      gauss_odd_sqfree n hodd hsq]; unfold J2; push_cast; rfl
  have hT4 : T2 (4 * n) (phiTw β n) k l =
      n * (jacobiSym (k ^ 2 + l ^ 2) n : ℝ) * T2 4 (fun a b ↦ al4 (n * a) * β (n * b)) k l := by
    rw [T2_eq_im, T2_eq_im, key l, key (-l), neg_sq, im_mul_ofReal, im_mul_ofReal]; ring
  rw [hT4]
  have hprod : T2 4 (fun a b ↦ al4 (n * a) * β (n * b)) k l =
      ((∑ r ∈ Ico (0 : ℤ) ((4 : ℕ) : ℤ), al4 (n * r) * s4 (r * k) : ℤ) : ℝ) *
        ((∑ s ∈ Ico (0 : ℤ) ((4 : ℕ) : ℤ), β (n * s) * c4 (s * l) : ℤ) : ℝ) := by
    unfold T2; rw [Int.cast_sum, Int.cast_sum, sum_mul_sum]
    refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
    rw [show 2 * π * ((r : ℝ) / ((4 : ℕ) : ℝ)) * k = π / 2 * ((r * k : ℤ) : ℝ) by push_cast; ring,
      show 2 * π * ((s : ℝ) / ((4 : ℕ) : ℝ)) * l = π / 2 * ((s * l : ℤ) : ℝ) by push_cast; ring,
      sin_quarter, cos_quarter]; push_cast; ring
  have hA4 : ∑ r ∈ Ico (0 : ℤ) ((4 : ℕ) : ℤ), al4 (n * r) * s4 (r * k) = s4 n * s4 k := by
    rw [sum_Ico4]; obtain ⟨c, hc⟩ := hodd; unfold al4 s4
    rcases (show (n : ℤ) % 4 = 1 ∨ (n : ℤ) % 4 = 3 by omega) with hn4 | hn4 <;>
      rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with hk4 | hk4 | hk4 | hk4 <;>
      (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])) <;> norm_num
  rw [hprod, hA4]; push_cast; ring

lemma phiTw_isPer2 (β : ℤ → ℤ) (hβ : ∀ b q : ℤ, β (b + 4 * q) = β b) (n : ℕ) : IsPer2 (4 * n) (phiTw β n) := fun a b ↦ by
  unfold phiTw; rw [show ((4 * n : ℕ) : ℤ) = 4 * (n : ℤ) by push_cast; ring]
  constructor
  · rw [show al4 (a + 4 * n) = al4 a by unfold al4; rw [show (a + 4 * (n : ℤ)) % 4 = a % 4 by omega]]
    congr 1; rw [jacobiSym.mod_left _ n, jacobiSym.mod_left (a ^ 2 + b ^ 2) n]
    congr 1; rw [show (a + 4 * (n : ℤ)) ^ 2 + b ^ 2 = (a ^ 2 + b ^ 2) + n * (8 * a + 16 * n) by ring, Int.add_mul_emod_self_left]
  · rw [hβ b n]; congr 1; rw [jacobiSym.mod_left _ n, jacobiSym.mod_left (a ^ 2 + b ^ 2) n]
    congr 1; rw [show a ^ 2 + (b + 4 * (n : ℤ)) ^ 2 = (a ^ 2 + b ^ 2) + n * (8 * b + 16 * n) by ring, Int.add_mul_emod_self_left]

lemma twCoeff_eq_latCoeff {D n : ℕ} (hD : D = 1 ∨ D = 4) (hodd : Odd n) (m : ℕ) :
    twCoeff D n m = latCoeff (phiTw (if D = 1 then bo4 else be4) n) m := by
  have hcm_eq : ∀ f : ℤ → ℤ → ℤ,
      ∑ z ∈ primSet m, f z.re z.im * z.re =
        ∑ v ∈ latFiber m, al4 v.1 * (if v.2 % 2 = 0 then f v.1 v.2 else 0) * v.1 := fun f ↦ by
    rw [← sum_subset (filter_subset (fun v : ℤ × ℤ ↦ v.1 % 4 = 1 ∧ v.2 % 2 = 0) (latFiber m)) (fun v hv hnot ↦ by
      simp only [mem_filter, hv, true_and, not_and] at hnot
      unfold al4; by_cases h1 : v.1 % 4 = 1 <;> [rw [if_pos h1, if_neg (hnot h1)]; rw [if_neg h1]] <;> ring)]
    refine sum_bij (fun z _ ↦ (z.re, z.im))
      (fun z hz ↦ by obtain ⟨hn, hp⟩ := mem_primSet.mp hz; rw [norm_eq_sq_add_sq] at hn; exact mem_filter.mpr ⟨mem_latFiber.mpr hn, hp.1, hp.2⟩)
      (fun _ _ _ _ h ↦ Zsqrtd.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
      (fun v hv ↦ by obtain ⟨hf, h1, h2⟩ := mem_filter.mp hv; exact ⟨⟨v.1, v.2⟩, mem_primSet.mpr ⟨by rw [norm_eq_sq_add_sq]; exact mem_latFiber.mp hf, h1, h2⟩, rfl⟩)
      (fun z hz ↦ by obtain ⟨_, h1, h2⟩ := mem_primSet.mp hz; unfold al4; rw [if_pos h1, if_pos h2, one_mul])
  have hrecip : ∀ {a b : ℤ}, a % 4 = 1 → b % 2 = 0 → a ^ 2 + b ^ 2 = (m : ℤ) → jacobiSym (n : ℤ) m = jacobiSym (a ^ 2 + b ^ 2) n := fun {a b} ha hb hab ↦ by
    have hm4 : m % 4 = 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j := ⟨b / 2, by omega⟩
      have : (m : ℤ) = 4 * (4 * k ^ 2 + 2 * k + j ^ 2) + 1 := (by linarith); omega
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four hm4 hodd, hab]
  unfold twCoeff cmTw cmCoeff latCoeff
  rcases hD with rfl | rfl
  · simp only [ite_true]; rw [mul_sum, mul_sum]
    have h1 : ∑ z ∈ primSet m, jacobiSym (n : ℤ) m * (chi8 m * z.re) =
        ∑ z ∈ primSet m, (bo4 z.im * jacobiSym (z.re ^ 2 + z.im ^ 2) n) * z.re := sum_congr rfl fun z hz ↦ by
      obtain ⟨hn, h1, h2⟩ := mem_primSet.mp hz; rw [norm_eq_sq_add_sq] at hn; rw [hrecip h1 h2 hn]
      have hchi : chi8 m = bo4 z.im := by
        obtain ⟨k, hk⟩ : ∃ k, z.re = 4 * k + 1 := ⟨z.re / 4, by omega⟩; unfold chi8 bo4
        by_cases hb4 : z.im % 4 = 0
        · obtain ⟨j, hj⟩ : ∃ j, z.im = 4 * j := ⟨z.im / 4, by omega⟩
          obtain ⟨N, hN⟩ : ∃ N : ℤ, (m : ℤ) = 8 * N + 1 := ⟨2 * k ^ 2 + k + 2 * j ^ 2, by rw [← hn, hk, hj]; ring⟩
          rw [if_pos hb4, if_neg (by omega), if_pos (by omega)]
        · obtain ⟨j, hj⟩ : ∃ j, z.im = 4 * j + 2 := ⟨z.im / 4, by omega⟩
          obtain ⟨N, hN⟩ : ∃ N : ℤ, (m : ℤ) = 8 * N + 5 := ⟨2 * k ^ 2 + k + 2 * j ^ 2 + 2 * j, by rw [← hn, hk, hj]; ring⟩
          rw [if_neg (by omega), if_neg (by omega), if_neg hb4, if_pos (by omega)]
      rw [hchi]; ring
    rw [h1, hcm_eq (fun a b ↦ bo4 b * jacobiSym (a ^ 2 + b ^ 2) n)]
    refine sum_congr rfl fun v _ ↦ ?_
    unfold phiTw bo4; by_cases hb : v.2 % 2 = 0 <;> [rw [if_pos hb]; rw [if_neg hb, if_neg (by omega), if_neg (by omega)]] <;> ring
  · simp only [show ¬ (4 : ℕ) = 1 by decide, ite_false]; rw [mul_sum]
    have h1 : ∑ z ∈ primSet m, jacobiSym (n : ℤ) m * z.re =
        ∑ z ∈ primSet m, (be4 z.im * jacobiSym (z.re ^ 2 + z.im ^ 2) n) * z.re := sum_congr rfl fun z hz ↦ by
      obtain ⟨hn, h1, h2⟩ := mem_primSet.mp hz; rw [norm_eq_sq_add_sq] at hn
      rw [hrecip h1 h2 hn]; unfold be4; rw [if_pos h2, one_mul]
    rw [h1, hcm_eq (fun a b ↦ be4 b * jacobiSym (a ^ 2 + b ^ 2) n)]
    refine sum_congr rfl fun v _ ↦ ?_
    unfold phiTw be4; by_cases hb : v.2 % 2 = 0 <;> simp [hb]

lemma theta_fe_finish {D n : ℕ} (hD : D = 1 ∨ D = 4) (hodd : Odd n) {β : ℤ → ℤ}
    (hβ : β = if D = 1 then bo4 else be4) (hper : IsPer2 (4 * n) (phiTw β n))
    {s ε t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hTh : ∀ {u : ℝ}, 0 < u → thetaG (4 * n) (phiTw β n) (1 / (s ^ 2 * u)) = ε * (s ^ 2 * u ^ 2 * thetaG (4 * n) (phiTw β n) u)) :
    (∑' m : ℕ, (twCoeff D n m : ℝ) * Real.exp (-(π / s) * m / t)) =
      ε * (t ^ 2 * ∑' m : ℕ, (twCoeff D n m : ℝ) * Real.exp (-(π / s) * m * t)) := by
  have hM : 0 < 4 * n := by have := hodd.pos; omega
  have hhas : ∀ {x : ℝ}, 0 < x → (∑' m : ℕ, (twCoeff D n m : ℝ) * Real.exp (-π * m * x)) =
      thetaG (4 * n) (phiTw β n) x := fun {x} hx ↦ by
    rw [← (hasSum_thetaG hM hper hx).tsum_eq]
    exact tsum_congr fun m ↦ by rw [twCoeff_eq_latCoeff hD hodd, hβ]
  have h1 : (∑' m : ℕ, (twCoeff D n m : ℝ) * Real.exp (-(π / s) * m / t)) = thetaG (4 * n) (phiTw β n) (1 / (s * t)) := by
    rw [← hhas (by positivity)]; exact tsum_congr fun m ↦ by congr 2; field_simp
  have h2 : (∑' m : ℕ, (twCoeff D n m : ℝ) * Real.exp (-(π / s) * m * t)) = thetaG (4 * n) (phiTw β n) (t / s) := by
    rw [← hhas (by positivity)]; exact tsum_congr fun m ↦ by congr 2; field_simp
  have h3 := hTh (u := t / s) (by positivity)
  rw [show 1 / (s ^ 2 * (t / s)) = 1 / (s * t) by field_simp, show s ^ 2 * (t / s) ^ 2 = t ^ 2 by field_simp] at h3
  rw [h1, h2, h3]

lemma theta_fe_even (n : ℕ) (hn : Squarefree n) (hodd : Odd n) {t : ℝ} (ht : 0 < t) :
    (∑' m : ℕ, (twCoeff 4 n m : ℝ) * Real.exp (-(π / (4 * n)) * m / t)) =
      (if n % 4 = 1 then (1 : ℝ) else -1) *
        (t ^ 2 * ∑' m : ℕ, (twCoeff 4 n m : ℝ) * Real.exp (-(π / (4 * n)) * m * t)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hodd.pos
  have hM : 0 < 4 * n := by have := hodd.pos; omega
  have hbe : ∀ b q : ℤ, be4 (b + 4 * q) = be4 b := fun b q ↦ by unfold be4; rw [show (b + 4 * q) % 2 = b % 2 by omega]
  have hper := phiTw_isPer2 be4 hbe n
  have hBe4 : ∀ l : ℤ, ∑ s ∈ Ico (0 : ℤ) ((4 : ℕ) : ℤ), be4 (n * s) * c4 (s * l) = if l % 2 = 0 then 2 else 0 := fun l ↦ by
    rw [sum_Ico4]; obtain ⟨c, hc⟩ := hodd; unfold be4 c4
    rcases (show (n : ℤ) % 4 = 1 ∨ (n : ℤ) % 4 = 3 by omega) with hn4 | hn4 <;>
      rcases (show l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 by omega) with hl4 | hl4 | hl4 | hl4 <;>
      (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])) <;> norm_num
  have hsgn : (s4 n : ℝ) = if n % 4 = 1 then (1 : ℝ) else -1 := by
    obtain ⟨c, hc⟩ := hodd; unfold s4
    by_cases h : n % 4 = 1 <;> [rw [if_pos h, if_pos (by omega)]; (rw [if_neg h, if_neg (by omega), if_pos (by omega)])] <;> norm_num
  rw [← hsgn]
  refine theta_fe_finish (Or.inr rfl) hodd (by simp) hper (s := 4 * n) (by positivity) ht fun {u} hu ↦ ?_
  set θ := thetaG (4 * n) (phiTw be4 n)
  set y : ℝ := 1 / ((4 * (n : ℝ)) ^ 2 * u) with hy
  have hB := hasSum_inv hM (phiTw be4 n) hu
  rw [show 1 / (((4 * n : ℕ) : ℝ) ^ 2 * u) = y by rw [hy]; push_cast; ring] at hB
  have hA := hasSum_latW hM hper (t := y) (by positivity)
  have hA' := ((Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)).hasSum_iff).mpr hA
  have key := hB.unique (((hA.add hA').mul_left (2 * (n : ℝ) * (s4 n : ℝ))).congr_fun fun ⟨k, l⟩ ↦ by
    rw [T2_phi hodd hn be4 hbe, hBe4]
    have hE : Real.exp (-π * ((((-k : ℤ)) : ℝ) ^ 2 + (l : ℝ) ^ 2) * y) = Real.exp (-π * ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) * y) := by
      congr 1; push_cast; ring
    have hw : s4 k * (if l % 2 = 0 then 2 else 0) * k = 2 * (al4 k * be4 l * k + al4 (-k) * be4 l * (-k)) := by
      unfold s4 al4 be4
      rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with hk | hk | hk | hk <;>
        rcases (show l % 2 = 0 ∨ l % 2 = 1 by omega) with hl | hl <;>
        (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])) <;> ring
    have hwR := congrArg (Int.cast : ℤ → ℝ) hw; push_cast at hwR ⊢
    simp only [Function.comp_apply, Equiv.prodCongr_apply, Equiv.neg_apply, Equiv.refl_apply, Prod.map_apply, phiTw, hE, neg_sq]
    push_cast
    linear_combination ((n : ℝ) * (jacobiSym (k ^ 2 + l ^ 2) n : ℝ) * (s4 n : ℝ) *
      Real.exp (-π * ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) * y)) * hwR)
  push_cast at key
  have key2 : (4 * (n : ℝ)) ^ 2 * u ^ 2 * θ u = (s4 n : ℝ) * θ y :=
    mul_left_cancel₀ hn'.ne' (by change _ = (2 * (n : ℝ) * (s4 n : ℝ)) * (θ y + θ y) at key; linear_combination (1 / 4 : ℝ) * key)
  change θ y = _; rw [key2, ← mul_assoc, s4_sq hodd, one_mul]

lemma theta_fe_odd (n : ℕ) (hn : Squarefree n) (hodd : Odd n) {t : ℝ} (ht : 0 < t) :
    (∑' m : ℕ, (twCoeff 1 n m : ℝ) * Real.exp (-(π / (n * √8)) * m / t)) =
      (if n % 8 = 1 ∨ n % 8 = 3 then (1 : ℝ) else -1) *
        (t ^ 2 * ∑' m : ℕ, (twCoeff 1 n m : ℝ) * Real.exp (-(π / (n * √8)) * m * t)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hodd.pos
  have hM : 0 < 4 * n := by have := hodd.pos; omega
  have hbo : ∀ b q : ℤ, bo4 (b + 4 * q) = bo4 b := fun b q ↦ by unfold bo4; rw [show (b + 4 * q) % 4 = b % 4 by omega]
  have hper := phiTw_isPer2 bo4 hbo n
  have hBo4 : ∀ l : ℤ, ∑ s ∈ Ico (0 : ℤ) ((4 : ℕ) : ℤ), bo4 (n * s) * c4 (s * l) = if l % 2 = 1 then 2 else 0 := fun l ↦ by
    rw [sum_Ico4]; obtain ⟨c, hc⟩ := hodd; unfold bo4 c4
    rcases (show (n : ℤ) % 4 = 1 ∨ (n : ℤ) % 4 = 3 by omega) with hn4 | hn4 <;>
      rcases (show l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 by omega) with hl4 | hl4 | hl4 | hl4 <;>
      (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])) <;> norm_num
  let wF : ℤ → ℤ → ℤ := fun u v ↦ if (u - v) % 4 = 1 then u - v else 0
  let wG : ℤ → ℤ → ℤ := fun a b ↦ al4 a * bo4 b * a
  have hrot4 : ∀ a b : ℤ, wF a b + wF b (-a) + wF (-a) (-b) + wF (-b) a =
      2 * (wG a b + wG b (-a) + wG (-a) (-b) + wG (-b) a) := fun a b ↦ by
    dsimp only [wF, wG]; unfold al4 bo4
    rcases (show a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 by omega) with ha | ha | ha | ha <;>
      rcases (show b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 by omega) with hb | hb | hb | hb <;>
      (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])) <;> ring
  let rotE : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p ↦ (p.2, -p.1), fun p ↦ (-p.2, p.1),
    fun _ ↦ Prod.ext (neg_neg _) rfl, fun _ ↦ Prod.ext rfl (neg_neg _)⟩
  have hsym : ∀ {f : ℤ × ℤ → ℝ} {S : ℝ}, HasSum f S →
      HasSum (fun p : ℤ × ℤ ↦ f p + f (p.2, -p.1) + f (-p.1, -p.2) + f (-p.2, p.1)) (4 * S) := fun {_ S} h ↦ by
    have h1 := rotE.hasSum_iff.mpr h; have h2 := rotE.hasSum_iff.mpr h1; have h3 := rotE.symm.hasSum_iff.mpr h
    have h4 := ((h.add h1).add h2).add h3; rw [show S + S + S + S = 4 * S by ring] at h4; exact h4.congr_fun fun _ ↦ rfl
  have hsgn : (s4 n : ℝ) * (jacobiSym 2 n : ℝ) = if n % 8 = 1 ∨ n % 8 = 3 then (1 : ℝ) else -1 := by
    rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]; obtain ⟨c, hc⟩ := hodd; unfold s4
    rcases (show n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 by omega) with h | h | h | h <;>
      (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])) <;> norm_num
  have hs0 : 0 < √8 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : ((n : ℝ) * √8) ^ 2 = 8 * (n : ℝ) ^ 2 := by rw [mul_pow, sq_sqrt (by norm_num)]; ring
  rw [← hsgn]
  refine theta_fe_finish (Or.inl rfl) hodd (by simp) hper (s := n * √8) (by positivity) ht fun {u} hu ↦ ?_
  rw [hs2]; set θ := thetaG (4 * n) (phiTw bo4 n)
  set y : ℝ := 1 / (16 * (n : ℝ) ^ 2 * u) with hy
  set x : ℝ := 1 / (8 * (n : ℝ) ^ 2 * u) with hx
  have hxy : x = 2 * y := by rw [hx, hy]; field_simp; ring
  have hB := hasSum_inv hM (phiTw bo4 n) hu
  rw [show 1 / (((4 * n : ℕ) : ℝ) ^ 2 * u) = y by rw [hy]; push_cast; ring] at hB
  have hinj : Function.Injective (fun q : ℤ × ℤ ↦ (q.1 - q.2, q.1 + q.2)) := fun _ _ hpq ↦ by
    simp only [Prod.mk.injEq] at hpq; exact Prod.ext (by omega) (by omega)
  have hB' := (hinj.hasSum_iff fun ⟨k, l⟩ hp ↦ by
    have hkl : ¬ (k % 2 = 1 ∧ l % 2 = 1) := fun ⟨h1, h2⟩ ↦
      hp ⟨((k + l) / 2, (l - k) / 2), Prod.ext (by simp; omega) (by simp; omega)⟩
    rw [T2_phi hodd hn bo4 hbo, hBo4]
    have hz : s4 k * (if l % 2 = 1 then 2 else 0) = 0 := by
      unfold s4; by_cases h1 : k % 2 = 1
      · rw [if_neg (fun h2 ↦ hkl ⟨h1, h2⟩), mul_zero]
      · rw [if_neg (by omega), if_neg (by omega), zero_mul]
    have hzR := congrArg (Int.cast : ℤ → ℝ) hz; push_cast at hzR ⊢; rw [mul_assoc (s4 n : ℝ), hzR]; ring).mpr hB
  set c₀ : ℝ := 2 * (n : ℝ) * (s4 n : ℝ) * (jacobiSym 2 n : ℝ) with hc₀
  have hF : HasSum (fun q : ℤ × ℤ ↦ c₀ * (((jacobiSym (q.1 ^ 2 + q.2 ^ 2) n * (wF q.1 q.2 + wF (-q.1) (-q.2)) : ℤ) : ℝ) *
      Real.exp (-π * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) * x))) (((4 * n : ℕ) : ℝ) ^ 3 * u ^ 2 * θ u) :=
    hB'.congr_fun fun ⟨a, b⟩ ↦ by
      simp only [Function.comp]
      rw [T2_phi hodd hn bo4 hbo, hBo4, show (a - b) ^ 2 + (a + b) ^ 2 = 2 * (a ^ 2 + b ^ 2) by ring, jacobiSym.mul_left,
        show -π * ((((a - b : ℤ)) : ℝ) ^ 2 + (((a + b : ℤ)) : ℝ) ^ 2) * y = -π * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * x by
          rw [hxy]; push_cast; ring]
      have hw : s4 (a - b) * (if (a + b) % 2 = 1 then 2 else 0) * (a - b) = 2 * (wF a b + wF (-a) (-b)) := by
        dsimp only [wF]; unfold s4
        rcases (show (a - b) % 4 = 0 ∨ (a - b) % 4 = 1 ∨ (a - b) % 4 = 2 ∨ (a - b) % 4 = 3 by omega) with hd | hd | hd | hd <;>
          (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])) <;> ring
      have hwR := congrArg (Int.cast : ℤ → ℝ) hw; push_cast at hwR ⊢; rw [hc₀]
      linear_combination (-(n : ℝ) * (jacobiSym 2 n : ℝ) * (jacobiSym (a ^ 2 + b ^ 2) n : ℝ) *
        (s4 n : ℝ) * Real.exp (-π * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * x)) * hwR
  have hG : HasSum (fun q : ℤ × ℤ ↦ ((jacobiSym (q.1 ^ 2 + q.2 ^ 2) n * wG q.1 q.2 : ℤ) : ℝ) *
      Real.exp (-π * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) * x)) (θ x) :=
    (hasSum_latW hM hper (t := x) (by positivity)).congr_fun fun ⟨a, b⟩ ↦ by
      congr 1; exact_mod_cast (by unfold phiTw; dsimp only [wG]; ring)
  have key := (hsym hF).unique (((hsym hG).mul_left (4 * c₀)).congr_fun fun ⟨a, b⟩ ↦ by
    have hE : ∀ p' : ℤ × ℤ, p'.1 ^ 2 + p'.2 ^ 2 = a ^ 2 + b ^ 2 →
        Real.exp (-π * ((p'.1 : ℝ) ^ 2 + (p'.2 : ℝ) ^ 2) * x) = Real.exp (-π * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * x) := fun p' hp' ↦ by
      congr 1; rw [show (p'.1 : ℝ) ^ 2 + (p'.2 : ℝ) ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 by exact_mod_cast hp']
    rw [hE (b, -a) (by ring), hE (-a, -b) (by ring), hE (-b, a) (by ring),
      show b ^ 2 + (-a) ^ 2 = a ^ 2 + b ^ 2 by ring, show (-a) ^ 2 + (-b) ^ 2 = a ^ 2 + b ^ 2 by ring,
      show (-b) ^ 2 + a ^ 2 = a ^ 2 + b ^ 2 by ring, neg_neg, neg_neg]
    have hr := congrArg (Int.cast : ℤ → ℝ) (hrot4 a b); push_cast at hr ⊢
    linear_combination (2 * c₀ * (jacobiSym (a ^ 2 + b ^ 2) n : ℝ) * Real.exp (-π * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * x)) * hr)
  have hj2 : (jacobiSym 2 n : ℝ) * (jacobiSym 2 n : ℝ) = 1 := by
    have hg : Int.gcd (2 : ℤ) (n : ℤ) = 1 := by
      have : Int.gcd ((2 : ℕ) : ℤ) (n : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact Nat.coprime_two_left.mpr hodd
      exact_mod_cast this
    have hsq2 := congrArg (Int.cast : ℤ → ℝ) (jacobiSym.sq_one hg); push_cast at hsq2; linarith [sq (jacobiSym 2 n : ℝ)]
  push_cast at key
  have key2 : 8 * (n : ℝ) ^ 2 * u ^ 2 * θ u = ((s4 n : ℝ) * (jacobiSym 2 n : ℝ)) * θ x :=
    mul_left_cancel₀ hn'.ne' (by rw [hc₀] at key; linear_combination (1 / 32 : ℝ) * key)
  rw [key2, ← mul_assoc]
  have hsq1 : (s4 n : ℝ) * (jacobiSym 2 n : ℝ) * ((s4 n : ℝ) * (jacobiSym 2 n : ℝ)) = 1 := by
    linear_combination ((jacobiSym 2 n : ℝ) * (jacobiSym 2 n : ℝ)) * s4_sq hodd + hj2
  rw [hsq1, one_mul]

lemma theta_fe_base {t : ℝ} (ht : 0 < t) :
    (∑' m : ℕ, (cmTw m : ℝ) * Real.exp (-(π / √8) * m / t)) =
      t ^ 2 * ∑' m : ℕ, (cmTw m : ℝ) * Real.exp (-(π / √8) * m * t) := by
  simpa [twCoeff] using theta_fe_odd 1 squarefree_one odd_one ht

end TwistedTheta

/- Section 4: Mellin transform continuation and central values -/

section MellinSection
open MeasureTheory

lemma lseriesSummable_twCoeff (D n : ℕ) {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun m : ℕ ↦ ((twCoeff D n m : ℤ) : ℂ)) s := by
  refine Summable.of_norm_bounded (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < s.re - 1)) fun m ↦ ?_
  rw [LSeries.norm_term_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp; positivity
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hb : ((|twCoeff D n m| : ℤ) : ℝ) ≤ m := by exact_mod_cast abs_twCoeff_le D n m
    rw [if_neg hm.ne', norm_intCast, ← Int.cast_abs, Real.rpow_sub hm0, Real.rpow_one, inv_div]
    exact div_le_div_of_nonneg_right hb (Real.rpow_nonneg hm0.le _)

lemma c_zero_of_bound {c : ℕ → ℝ} (hb : ∀ n : ℕ, |c n| ≤ n) : c 0 = 0 :=
  abs_nonpos_iff.mp (by simpa using hb 0)

lemma theta_summable {c : ℕ → ℝ} {κ t : ℝ} (hκ : 0 < κ) (hb : ∀ n : ℕ, |c n| ≤ n) (ht : 0 < t) :
    Summable fun n : ℕ ↦ c n * Real.exp (-κ * n * t) :=
  Summable.of_norm_bounded (Real.summable_pow_mul_exp_neg_nat_mul 1 (mul_pos hκ ht)) fun n ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, pow_one,
      show -κ * (n : ℝ) * t = -(κ * t) * n by ring]
    exact mul_le_mul_of_nonneg_right (hb n) (Real.exp_pos _).le

lemma theta_continuousOn {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hb : ∀ n : ℕ, |c n| ≤ n) :
    ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, c n * Real.exp (-κ * n * t)) (Set.Ioi 0) := fun x hx ↦ by
  have hx0 : 0 < x := hx
  have hc : ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, c n * Real.exp (-κ * n * t)) (Set.Ioi (x / 2)) :=
    continuousOn_tsum (fun n ↦ by fun_prop) (Real.summable_pow_mul_exp_neg_nat_mul 1 (mul_pos hκ (half_pos hx0)))
      fun n t ht ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, pow_one]
        exact mul_le_mul (hb n) (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (mul_nonneg hκ.le (Nat.cast_nonneg n)) (sub_nonneg.mpr (le_of_lt ht))]))
          (Real.exp_pos _).le (Nat.cast_nonneg n)
  exact (hc.continuousAt (Ioi_mem_nhds (by linarith))).continuousWithinAt

lemma theta_isBigO {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hb : ∀ n : ℕ, |c n| ≤ n) (r : ℝ) :
    Asymptotics.IsBigO atTop (fun t : ℝ ↦ ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) (fun t : ℝ ↦ t ^ r) := by
  have h1 : Asymptotics.IsBigO atTop (fun t : ℝ ↦ ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ))
      (fun t : ℝ ↦ Real.exp (-(κ / 2) * t)) := by
    refine Asymptotics.IsBigO.of_bound (∑' n : ℕ, (n : ℝ) ^ 1 * Real.exp (-(κ * (1 / 2)) * n)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine tsum_of_norm_bounded ((Real.summable_pow_mul_exp_neg_nat_mul 1 (by positivity : 0 < κ * (1 / 2))).hasSum.mul_right _) fun n ↦ ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, pow_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [c_zero_of_bound hb]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hexp : Real.exp (-κ * n * t) ≤ Real.exp (-(κ * (1 / 2)) * n) * Real.exp (-(κ / 2) * t) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (show (n : ℝ) / 2 + t / 2 ≤ n * t by nlinarith) hκ.le])
      linarith [mul_le_mul (hb n) hexp (Real.exp_pos _).le (Nat.cast_nonneg n)]
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop (half_pos hκ) r).isBigO

lemma mellin_of_fe {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hb : ∀ n : ℕ, |c n| ≤ n) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hFE : ∀ t : ℝ, 0 < t → (∑' n : ℕ, c n * Real.exp (-κ * n / t)) = ε * (t ^ 2 * ∑' n : ℕ, c n * Real.exp (-κ * n * t))) :
    Differentiable ℂ (mellin (fun t : ℝ ↦ ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ))) ∧
      (∀ s : ℂ, MellinConvergent (fun t : ℝ ↦ ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) s) ∧
      (ε = -1 → mellin (fun t : ℝ ↦ ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) 1 = 0) := by
  let F : ℝ → ℂ := fun t ↦ ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)
  have hε0 : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hint : LocallyIntegrableOn F (Set.Ioi 0) volume := (continuous_ofReal.comp_continuousOn (theta_continuousOn hκ hb)).locallyIntegrableOn measurableSet_Ioi
  let P : WeakFEPair ℂ :=
    { f := F, g := F, k := 2, ε := (ε : ℂ), f₀ := 0, g₀ := 0, hf_int := hint, hg_int := hint, hk := two_pos, hε := hε0
      h_feq := fun x hx ↦ by
        simp only [F, Real.rpow_two]
        have h1 : (∑' n : ℕ, c n * Real.exp (-κ * n * (1 / x))) = ε * (x ^ 2 * ∑' n : ℕ, c n * Real.exp (-κ * n * x)) := by
          rw [← hFE x hx]; exact tsum_congr fun n ↦ by rw [mul_one_div]
        rw [h1]; push_cast; ring
      hf_top := fun r ↦ by simpa [F] using theta_isBigO hκ hb r
      hg_top := fun r ↦ by simpa [F] using theta_isBigO hκ hb r }
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  refine ⟨by have hd := hP.differentiable_Λ; rwa [hP.Λ_eq] at hd, fun s ↦ (hP.hasMellin s).1, fun hneg ↦ ?_⟩
  have h := P.functional_equation 1; rw [hP.Λ_eq, hP.symm_Λ_eq] at h
  change mellin F (((2 : ℝ) : ℂ) - 1) = (ε : ℂ) • mellin F 1 at h
  rw [hneg, show ((2 : ℝ) : ℂ) - 1 = 1 by norm_num, ofReal_neg, ofReal_one, neg_one_smul] at h
  linear_combination (1 / 2 : ℂ) * h

lemma mellin_theta_eq {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hb : ∀ n : ℕ, |c n| ≤ n) {s : ℂ}
    (hs : 0 < s.re) (hsum : LSeriesSummable (fun n : ℕ ↦ (c n : ℂ)) s) :
    mellin (fun t : ℝ ↦ ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) s =
      Gamma s * (κ : ℂ) ^ (-s) * LSeries (fun n : ℕ ↦ (c n : ℂ)) s := by
  have hc0 := c_zero_of_bound hb
  have hκc : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ.ne'
  have hmel : HasSum (fun n : ℕ ↦ Gamma s * (c n : ℂ) / ((κ * n : ℝ) : ℂ) ^ s)
      (mellin (fun t : ℝ ↦ ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) s) := by
    refine hasSum_mellin (a := fun n : ℕ ↦ (c n : ℂ)) (p := fun n : ℕ ↦ κ * n)
      (fun n ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · left; simp [hc0]
        · right; have : (0 : ℝ) < n := by exact_mod_cast hn
          positivity)
      hs (fun t ht ↦ (hasSum_ofReal.mpr (theta_summable hκ hb (Set.mem_Ioi.mp ht)).hasSum).congr_fun fun n ↦ by rw [ofReal_mul]; congr 3; ring) ?_
    refine (hsum.norm.mul_left (κ ^ (-s.re))).congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hc0]
    · have : (0 : ℝ) < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
      have : (0 : ℝ) < κ ^ s.re := Real.rpow_pos_of_pos hκ _
      rw [if_neg hn.ne', Real.mul_rpow hκ.le (Nat.cast_nonneg n), Real.rpow_neg hκ.le]; field_simp
  refine (hmel.congr_fun fun n ↦ ?_).unique (hsum.hasSum.mul_left _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hc0]
  · have : ((n : ℕ) : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn.ne'))
    have : (κ : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hκc)
    rw [LSeries.term_of_ne_zero hn.ne', ofReal_mul, mul_cpow_ofReal_nonneg hκ.le (Nat.cast_nonneg n),
      cpow_neg, ofReal_natCast]; field_simp

lemma mellin_theta_one {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hb : ∀ n : ℕ, |c n| ≤ n)
    (hFE : ∀ t : ℝ, 0 < t → (∑' n : ℕ, c n * Real.exp (-κ * n / t)) = t ^ 2 * ∑' n : ℕ, c n * Real.exp (-κ * n * t)) :
    mellin (fun t : ℝ ↦ ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) 1 =
      ((2 / κ * ∑' n : ℕ, c n * Real.exp (-κ * n) / n : ℝ) : ℂ) := by
  let G : ℝ → ℝ := fun t ↦ ∑' n : ℕ, c n * Real.exp (-κ * n * t)
  have hintR : IntegrableOn G (Set.Ioi 0) := by
    have h := (mellin_of_fe hκ hb (Or.inl rfl) (by simpa using hFE)).2.1 1
    unfold MellinConvergent at h; simp only [sub_self, cpow_zero, one_smul] at h; exact h.re
  have hmel : mellin (fun t : ℝ ↦ (G t : ℂ)) 1 = ((∫ t in Set.Ioi 0, G t : ℝ) : ℂ) := by
    unfold mellin; simp only [sub_self, cpow_zero, one_smul]; exact integral_ofReal
  have htwo : ∫ t in Set.Ioi (0 : ℝ), G t = 2 * ∫ t in Set.Ioi (1 : ℝ), G t := by
    have hsub := integral_comp_rpow_Ioi ((Set.Ioi (1 : ℝ)).indicator G) (p := -1) (by norm_num)
    have hR : ∫ y in Set.Ioi (0 : ℝ), (Set.Ioi (1 : ℝ)).indicator G y = ∫ y in Set.Ioi (1 : ℝ), G y := by
      rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]
    have hL : ∫ x in Set.Ioi (0 : ℝ), (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • (Set.Ioi (1 : ℝ)).indicator G (x ^ (-1 : ℝ)) =
        ∫ x in Set.Ioc (0 : ℝ) 1, G x := by
      rw [integral_Ioc_eq_integral_Ioo, ← Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, ← setIntegral_indicator measurableSet_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hx
      rw [Real.rpow_neg_one, ← one_div, show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hx0.le,
        Real.rpow_two, abs_neg, abs_one, one_mul, smul_eq_mul]
      by_cases hx1 : x < 1
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ((lt_div_iff₀ hx0).mpr (by linarith))),
          Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hx0, hx1⟩)]
        have hsym : G (1 / x) = x ^ 2 * G x := by dsimp only [G]; rw [← hFE x hx0]; exact tsum_congr fun n ↦ by rw [mul_one_div]
        rw [hsym]; field_simp
      · rw [Set.indicator_of_notMem (Set.notMem_Ioi.mpr ((div_le_iff₀ hx0).mpr (by linarith))),
          Set.indicator_of_notMem (fun h ↦ hx1 h.2), mul_zero]
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hintR.mono_set Set.Ioc_subset_Ioi_self) (hintR.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      ← hL, hsub, hR]; ring
  have hint_exp : ∀ {n : ℕ}, 1 ≤ n → ∫ t in Set.Ioi (1 : ℝ), Real.exp (-κ * n * t) = Real.exp (-κ * n) / (κ * n) := fun {n} hn ↦ by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    rw [integral_exp_mul_Ioi (by nlinarith) 1, mul_one, neg_mul, neg_div_neg_eq]
  have hint_term : ∀ n : ℕ, Integrable (fun t : ℝ ↦ c n * Real.exp (-κ * n * t)) (volume.restrict (Set.Ioi 1)) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [c_zero_of_bound hb, zero_mul]; exact integrable_zero _ _ _
    · simpa only [neg_mul] using (exp_neg_integrableOn_Ioi 1 (mul_pos hκ (by exact_mod_cast hn))).const_mul (c n)
  have hsum_norm : Summable fun n : ℕ ↦ ∫ t in Set.Ioi (1 : ℝ), ‖c n * Real.exp (-κ * n * t)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ _root_.norm_nonneg _)
      (fun n ↦ ?_) ((Real.summable_pow_mul_exp_neg_nat_mul 0 hκ).mul_left (1 / κ))
    have hnorm : ∫ t in Set.Ioi (1 : ℝ), ‖c n * Real.exp (-κ * n * t)‖ = |c n| * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-κ * n * t) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hnorm, pow_zero, one_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [c_zero_of_bound hb]; positivity
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      rw [hint_exp hn]
      exact (mul_le_mul_of_nonneg_right (hb n) (by positivity)).trans (le_of_eq (by field_simp))
  have htsum : ∫ t in Set.Ioi (1 : ℝ), G t = 1 / κ * ∑' n : ℕ, c n * Real.exp (-κ * n) / n := by
    rw [← integral_tsum_of_summable_integral_norm hint_term hsum_norm, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [c_zero_of_bound hb]
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      rw [integral_const_mul, hint_exp hn]; field_simp
  rw [hmel, htwo, htsum]; congr 1; ring

end MellinSection

/- Section 5: Fourier primitive, Fricke reflection, quarter-translation, and radial cusp limits -/

section FourierCusps
open Real (pi_pos pi_gt_three sq_sqrt)
open scoped Real

noncomputable def eF (m : ℕ) (z : ℂ) : ℂ := exp (2 * (π : ℂ) * I * (m : ℂ) * z)
noncomputable def fSer (c : ℕ → ℝ) (z : ℂ) : ℂ := ∑' m : ℕ, (c m : ℂ) * eF m z
noncomputable def FSer (c : ℕ → ℝ) (z : ℂ) : ℂ := ∑' m : ℕ, (c m : ℂ) / (m : ℂ) * eF m z
noncomputable def frickeS (N : ℝ) (z : ℂ) : ℂ := -1 / ((N : ℂ) * z)
noncomputable def omegaC (c : ℕ → ℝ) (κ : ℝ) : ℝ := 2 * ∑' m : ℕ, c m * Real.exp (-κ * m) / m
noncomputable def Bser (τ : ℝ) : ℝ := ∑' m : ℕ, (m : ℝ) ^ 2 * Real.exp (-(2 * π * m * τ))

lemma norm_eF (m : ℕ) (z : ℂ) : ‖eF m z‖ = Real.exp (-(2 * π * m * z.im)) := by
  unfold eF; rw [norm_exp]; congr 1
  rw [show 2 * (π : ℂ) * I * (m : ℂ) * z = ((2 * π * m : ℝ) : ℂ) * (I * z) by push_cast; ring, re_ofReal_mul, I_mul_re]; ring

lemma eF_add (m : ℕ) (z w : ℂ) : eF m (z + w) = eF m z * eF m w := by
  unfold eF; rw [← exp_add]; congr 1; ring

lemma hasDerivAt_eF (m : ℕ) (z : ℂ) : HasDerivAt (eF m) (eF m z * (2 * (π : ℂ) * I * (m : ℂ))) z := by
  unfold eF; simpa only [id, mul_one] using ((hasDerivAt_id z).const_mul (2 * (π : ℂ) * I * (m : ℂ))).cexp

lemma Bser_term_le {τ : ℝ} (hτ : 0 < τ) (m : ℕ) :
    (m : ℝ) ^ 2 * Real.exp (-(2 * π * m * τ)) ≤ 2 / (π * τ) ^ 2 * Real.exp (-(π * τ)) ^ m := by
  have hpi := pi_pos
  have hu : 0 ≤ π * τ * m := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hu
  have h4 : Real.exp (π * τ * m) * Real.exp (-(π * τ * m)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [show Real.exp (-(2 * π * m * τ)) = Real.exp (-(π * τ * m)) * Real.exp (-(π * τ * m)) by rw [← Real.exp_add]; congr 1; ring,
    show Real.exp (-(π * τ)) ^ m = Real.exp (-(π * τ * m)) by rw [← Real.exp_nat_mul]; congr 1; ring, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr ?_) (Real.exp_pos _).le
  have h5 : (m : ℝ) ^ 2 * (π * τ) ^ 2 ≤ 2 * Real.exp (π * τ * m) := by linarith [show (π * τ * m) ^ 2 = (m : ℝ) ^ 2 * (π * τ) ^ 2 by ring]
  have h6 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-(π * τ * m))).le
  rw [mul_assoc 2, h4, mul_one] at h6; linarith [show (m : ℝ) ^ 2 * Real.exp (-(π * τ * m)) * (π * τ) ^ 2 = (m : ℝ) ^ 2 * (π * τ) ^ 2 * Real.exp (-(π * τ * m)) by ring]

lemma summable_Bser {τ : ℝ} (hτ : 0 < τ) : Summable (fun m : ℕ ↦ (m : ℝ) ^ 2 * Real.exp (-(2 * π * m * τ))) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (Bser_term_le hτ)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith [pi_pos]))).mul_left _)

lemma Bser_le {τ : ℝ} (hτ : 0 < τ) : Bser τ ≤ 1 / τ ^ 2 + 1 / τ ^ 3 := by
  have hpi := pi_gt_three; have hq0 : 0 < Real.exp (-(π * τ)) := Real.exp_pos _
  have hq1 : Real.exp (-(π * τ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1 : Bser τ ≤ 2 / (π * τ) ^ 2 * (1 - Real.exp (-(π * τ)))⁻¹ := by
    have := (summable_Bser hτ).tsum_le_tsum (Bser_term_le hτ) ((summable_geometric_of_lt_one hq0.le hq1).mul_left _)
    rwa [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1] at this
  have h2 : Real.exp (-(π * τ)) ≤ 1 / (1 + π * τ) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (π * τ)])
  have h4 : (1 - Real.exp (-(π * τ)))⁻¹ ≤ 1 + 1 / (π * τ) := by
    rw [inv_le_comm₀ (by linarith) (by positivity)]
    have : 1 - 1 / (1 + π * τ) = (1 + 1 / (π * τ))⁻¹ := by field_simp; ring
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 / (π * τ) ^ 2)
  rw [show 2 / (π * τ) ^ 2 * (1 + 1 / (π * τ)) = 2 / π ^ 2 * (1 / τ ^ 2) + 2 / π ^ 3 * (1 / τ ^ 3) by field_simp] at h5
  have h7 : 2 / π ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have h8 : 2 / π ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [pow_le_pow_left₀ (by norm_num) hpi.le 3])
  nlinarith [show 0 ≤ 1 / τ ^ 2 by positivity, show 0 ≤ 1 / τ ^ 3 by positivity]

lemma norm_fSer_term_le {c : ℕ → ℝ} (hb : ∀ m : ℕ, |c m| ≤ m) (m : ℕ) {z : ℂ} {δ : ℝ} (hz : δ ≤ z.im) :
    ‖(c m : ℂ) * eF m z‖ ≤ (m : ℝ) ^ 2 * Real.exp (-(2 * π * m * δ)) := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, norm_eF]
  refine mul_le_mul ((hb m).trans ?_) (Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ 2 * π * m by positivity]))
    (Real.exp_pos _).le (by positivity)
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  · have : (1 : ℝ) ≤ m := (by exact_mod_cast hm); nlinarith

lemma norm_FSer_term_le {c : ℕ → ℝ} (hb : ∀ m : ℕ, |c m| ≤ m) (m : ℕ) {z : ℂ} {δ : ℝ} (hz : δ ≤ z.im) :
    ‖(c m : ℂ) / (m : ℂ) * eF m z‖ ≤ (m : ℝ) ^ 2 * Real.exp (-(2 * π * m * δ)) := by
  rw [norm_mul, norm_div, norm_real, Real.norm_eq_abs, norm_natCast, norm_eF]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ 2 * π * m by positivity]))
    (Real.exp_pos _).le (by positivity)
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  · have : (1 : ℝ) ≤ m := (by exact_mod_cast hm); rw [div_le_iff₀ (by linarith)]; exact (hb m).trans (by nlinarith)

lemma summable_fSer {c : ℕ → ℝ} (hb : ∀ m : ℕ, |c m| ≤ m) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun m : ℕ ↦ (c m : ℂ) * eF m z) :=
  Summable.of_norm_bounded (summable_Bser hz) (fun m ↦ norm_fSer_term_le hb m le_rfl)

lemma summable_FSer {c : ℕ → ℝ} (hb : ∀ m : ℕ, |c m| ≤ m) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun m : ℕ ↦ (c m : ℂ) / (m : ℂ) * eF m z) :=
  Summable.of_norm_bounded (summable_Bser hz) (fun m ↦ norm_FSer_term_le hb m le_rfl)

lemma differentiableAt_fSer {c : ℕ → ℝ} (hb : ∀ m : ℕ, |c m| ≤ m) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (fSer c) z :=
  (differentiableOn_tsum_of_summable_norm (U := {w : ℂ | z.im / 2 < w.im}) (summable_Bser (half_pos hz))
    (fun m ↦ (show Differentiable ℂ (fun w ↦ (c m : ℂ) * eF m w) from fun w ↦ (hasDerivAt_eF m w).differentiableAt.const_mul _).differentiableOn)
    (isOpen_lt continuous_const continuous_im) (fun m _ hw ↦ norm_fSer_term_le hb m (le_of_lt hw))).differentiableAt
    ((isOpen_lt continuous_const continuous_im).mem_nhds (by show z.im / 2 < z.im; linarith))

lemma hasDerivAt_FSer {c : ℕ → ℝ} (hb : ∀ m : ℕ, |c m| ≤ m) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (FSer c) (2 * (π : ℂ) * I * fSer c z) z := by
  have hdiff : DifferentiableAt ℂ (FSer c) z :=
    (differentiableOn_tsum_of_summable_norm (U := {w : ℂ | z.im / 2 < w.im}) (summable_Bser (half_pos hz))
      (fun m ↦ (show Differentiable ℂ (fun w ↦ (c m : ℂ) / (m : ℂ) * eF m w) from fun w ↦ (hasDerivAt_eF m w).differentiableAt.const_mul _).differentiableOn)
      (isOpen_lt continuous_const continuous_im) (fun m _ hw ↦ norm_FSer_term_le hb m (le_of_lt hw))).differentiableAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds (by show z.im / 2 < z.im; linarith))
  have h := hasSum_deriv_of_summable_norm (F := fun (m : ℕ) (w : ℂ) ↦ (c m : ℂ) / (m : ℂ) * eF m w)
    (U := {w : ℂ | z.im / 2 < w.im}) (z := z) (summable_Bser (half_pos hz))
    (fun m ↦ (show Differentiable ℂ (fun w ↦ (c m : ℂ) / (m : ℂ) * eF m w) from fun w ↦ (hasDerivAt_eF m w).differentiableAt.const_mul _).differentiableOn)
    (isOpen_lt continuous_const continuous_im) (fun m _ hw ↦ norm_FSer_term_le hb m (le_of_lt hw))
    (by show z.im / 2 < z.im; linarith)
  have hd : deriv (FSer c) z = 2 * (π : ℂ) * I * fSer c z := by
    have h3 := h.tsum_eq
    have hterm : ∀ m : ℕ, deriv (fun w : ℂ ↦ (c m : ℂ) / (m : ℂ) * eF m w) z = 2 * (π : ℂ) * I * ((c m : ℂ) * eF m z) := fun m ↦ by
      rw [((hasDerivAt_eF m z).const_mul _).deriv]
      rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [c_zero_of_bound hb]
      · have : (m : ℂ) ≠ 0 := (by exact_mod_cast hm.ne'); field_simp
    simp only [hterm] at h3; rw [tsum_mul_left] at h3; exact h3.symm
  rw [← hd]; exact hdiff.hasDerivAt

lemma frickeS_im (N : ℝ) (z : ℂ) : (frickeS N z).im = z.im / (N * normSq z) := by
  have : frickeS N z = ((-(1 / N) : ℝ) : ℂ) * z⁻¹ := by unfold frickeS; push_cast; rw [div_eq_mul_inv, mul_inv]; ring
  rw [this, im_ofReal_mul, inv_im]; ring

lemma frickeS_im_pos {N : ℝ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) : 0 < (frickeS N z).im := by
  rw [frickeS_im]; have := normSq_pos.mpr (show z ≠ 0 by rintro rfl; simp at hz); positivity

lemma hasDerivAt_frickeS (N : ℝ) {z : ℂ} (hz : z ≠ 0) : HasDerivAt (frickeS N) (1 / ((N : ℂ) * z ^ 2)) z := by
  have e : frickeS N = fun w : ℂ ↦ ((-(1 / N) : ℝ) : ℂ) * w⁻¹ := funext fun w ↦ by
    unfold frickeS; push_cast; rw [div_eq_mul_inv, mul_inv]; ring
  rw [e]; exact ((hasDerivAt_inv hz).const_mul _).congr_deriv (by push_cast; ring)

lemma frickeS_mul_I {N s : ℝ} (hN : N ≠ 0) (hs : s ≠ 0) : frickeS N ((s : ℂ) * I) = ((1 / (N * s) : ℝ) : ℂ) * I := by
  have hN' : (N : ℂ) ≠ 0 := ofReal_ne_zero.mpr hN
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
  unfold frickeS; push_cast; rw [div_eq_iff (mul_ne_zero hN' (mul_ne_zero hs' I_ne_zero))]; field_simp; rw [I_sq]

lemma eF_mul_I (m : ℕ) (s : ℝ) : eF m ((s : ℂ) * I) = ((Real.exp (-(2 * π * m * s)) : ℝ) : ℂ) := by
  unfold eF; rw [ofReal_exp]; congr 1; push_cast; linear_combination (2 * (π : ℂ) * (m : ℂ) * (s : ℂ)) * I_mul_I

lemma fricke_fSer {c : ℕ → ℝ} (hb : ∀ m : ℕ, |c m| ≤ m) {κ N : ℝ} (hκ : 0 < κ) (hN : N * κ ^ 2 = 4 * π ^ 2)
    (hFE : ∀ t : ℝ, 0 < t → (∑' m : ℕ, c m * Real.exp (-κ * m / t)) = t ^ 2 * ∑' m : ℕ, c m * Real.exp (-κ * m * t))
    {z : ℂ} (hz : 0 < z.im) : fSer c (frickeS N z) = -((N : ℂ) * z ^ 2) * fSer c z := by
  have hpi := pi_pos
  have hNpos : 0 < N := by nlinarith [show 0 < κ ^ 2 by positivity, show 0 < 4 * π ^ 2 by positivity]
  have hNeq : N = 4 * π ^ 2 / κ ^ 2 := (eq_div_iff (by positivity)).mpr hN
  have hUo : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
  have h1 : AnalyticOnNhd ℂ (fun w : ℂ ↦ fSer c (frickeS N w)) {w : ℂ | 0 < w.im} :=
    DifferentiableOn.analyticOnNhd (fun w hw ↦
      ((differentiableAt_fSer hb (frickeS_im_pos hNpos hw)).comp w
        (hasDerivAt_frickeS N (by rintro rfl; simp at hw)).differentiableAt).differentiableWithinAt) hUo
  have h2 : AnalyticOnNhd ℂ (fun w : ℂ ↦ -((N : ℂ) * w ^ 2) * fSer c w) {w : ℂ | 0 < w.im} :=
    DifferentiableOn.analyticOnNhd (fun w hw ↦ (DifferentiableAt.mul (by fun_prop) (differentiableAt_fSer hb hw)).differentiableWithinAt) hUo
  let γ : ℝ → ℂ := fun t ↦ ((κ * t / (2 * π) : ℝ) : ℂ) * I
  have haxis : ∀ t : ℝ, 0 < t → fSer c (frickeS N (γ t)) = -((N : ℂ) * (γ t) ^ 2) * fSer c (γ t) := fun t ht ↦ by
    dsimp only [γ]; rw [frickeS_mul_I hNpos.ne' (by positivity)]
    simp only [fSer, eF_mul_I, ← ofReal_mul, ← ofReal_tsum]
    have e1 : (∑' m : ℕ, c m * Real.exp (-(2 * π * m * (1 / (N * (κ * t / (2 * π))))))) =
        ∑' m : ℕ, c m * Real.exp (-κ * m / t) := tsum_congr fun m ↦ by
      congr 2; rw [show 1 / (N * (κ * t / (2 * π))) = κ / (2 * π * t) by rw [hNeq]; field_simp; norm_num]; field_simp
    have e2 : (∑' m : ℕ, c m * Real.exp (-(2 * π * m * (κ * t / (2 * π))))) =
        ∑' m : ℕ, c m * Real.exp (-κ * m * t) := tsum_congr fun m ↦ by congr 2; field_simp
    rw [e1, e2, hFE t ht, mul_pow, I_sq,
      show -((N : ℂ) * (((κ * t / (2 * π) : ℝ) : ℂ) ^ 2 * -1)) = ((t ^ 2 : ℝ) : ℂ) by
        rw [show t ^ 2 = N * (κ * t / (2 * π)) ^ 2 by rw [hNeq]; field_simp; norm_num]; push_cast; ring]
    push_cast; ring
  have hφ : Tendsto γ (𝓝[≠] 1) (𝓝[≠] (γ 1)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact ((show Continuous γ by dsimp [γ]; fun_prop).tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht h; apply ht
      have h4 : κ * t / (2 * π) = κ * 1 / (2 * π) := by exact_mod_cast mul_right_cancel₀ I_ne_zero h
      field_simp at h4; exact h4
  exact h1.eqOn_of_preconnected_of_frequently_eq h2 (convex_halfSpace_im_gt 0).isPreconnected
    (by show 0 < (γ 1).im; dsimp [γ]; simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]; positivity)
    (hφ.frequently (Eventually.frequently (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with t ht; exact haxis t ht))) hz

lemma fricke_FSer {c : ℕ → ℝ} (hb : ∀ m : ℕ, |c m| ≤ m) {κ N : ℝ} (hκ : 0 < κ) (hN : N * κ ^ 2 = 4 * π ^ 2)
    (hFE : ∀ t : ℝ, 0 < t → (∑' m : ℕ, c m * Real.exp (-κ * m / t)) = t ^ 2 * ∑' m : ℕ, c m * Real.exp (-κ * m * t))
    {z : ℂ} (hz : 0 < z.im) : FSer c (frickeS N z) + FSer c z = ((omegaC c κ : ℝ) : ℂ) := by
  have hpi := pi_pos
  have hNpos : 0 < N := by nlinarith [show 0 < κ ^ 2 by positivity, show 0 < 4 * π ^ 2 by positivity]
  have hNeq : N = 4 * π ^ 2 / κ ^ 2 := (eq_div_iff (by positivity)).mpr hN
  have hderiv : ∀ w ∈ {w : ℂ | 0 < w.im}, HasDerivAt (fun w ↦ FSer c (frickeS N w) + FSer c w) 0 w := fun w hw ↦ by
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    have : (N : ℂ) ≠ 0 := ofReal_ne_zero.mpr hNpos.ne'
    refine (((hasDerivAt_FSer hb (frickeS_im_pos hNpos hw)).comp w (hasDerivAt_frickeS N hw0)).add
      (hasDerivAt_FSer hb hw)).congr_deriv ?_
    rw [fricke_fSer hb hκ hN hFE hw]; field_simp; ring
  let z₀ : ℂ := ((κ / (2 * π) : ℝ) : ℂ) * I
  have hz₀ : z₀ ∈ {w : ℂ | 0 < w.im} := by
    show 0 < z₀.im; dsimp [z₀]; simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]; positivity
  have hconst := (isOpen_lt continuous_const continuous_im).is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
    (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt) (fun w hw ↦ (hderiv w hw).deriv) hz hz₀
  have hfix : frickeS N z₀ = z₀ := by
    dsimp [z₀]; rw [frickeS_mul_I hNpos.ne' (by positivity)]; congr 2; rw [hNeq]; field_simp; norm_num
  have hval : FSer c z₀ = ((∑' m : ℕ, c m * Real.exp (-κ * m) / m : ℝ) : ℂ) := by
    dsimp [z₀]; simp only [FSer, eF_mul_I, ← ofReal_natCast, ← ofReal_div, ← ofReal_mul, ← ofReal_tsum]
    congr 1; exact tsum_congr fun m ↦ by rw [show -(2 * π * m * (κ / (2 * π))) = -κ * m by field_simp]; ring
  rw [hconst, hfix, hval]; unfold omegaC; push_cast; ring

def GoodC (c : ℕ → ℝ) (ω : ℝ) (r : ℝ) (β : ℂ) : Prop :=
  Tendsto (fun t : ℝ ↦ FSer c ((r : ℂ) + (t : ℂ) * I)) (𝓝[>] 0) (𝓝 ((ω : ℂ) * β)) ∧
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ 2 * fSer c ((r : ℂ) + (t : ℂ) * I)) (𝓝[>] 0) (𝓝 0)

lemma tendsto_FSer_axis {c : ℕ → ℝ} (hb : ∀ m : ℕ, |c m| ≤ m) {κ N : ℝ} (hκ : 0 < κ) (hN : N * κ ^ 2 = 4 * π ^ 2)
    (hFE : ∀ t : ℝ, 0 < t → (∑' m : ℕ, c m * Real.exp (-κ * m / t)) = t ^ 2 * ∑' m : ℕ, c m * Real.exp (-κ * m * t)) :
    GoodC c (omegaC c κ) 0 1 := by
  have hNpos : 0 < N := by nlinarith [show 0 < κ ^ 2 by positivity, show 0 < 4 * π ^ 2 by positivity, pi_pos]
  have hpoly : ∀ K : ℝ, Tendsto (fun t : ℝ ↦ K * ((N * t) ^ 2 + (N * t) ^ 3)) (𝓝[>] 0) (𝓝 0) := fun K ↦ by
    have h := (show Continuous (fun t : ℝ ↦ K * ((N * t) ^ 2 + (N * t) ^ 3)) by fun_prop).tendsto 0
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hBinv : ∀ {t : ℝ}, 0 < t → Bser (1 / (N * t)) ≤ (N * t) ^ 2 + (N * t) ^ 3 := fun {t} ht ↦ by
    have h := Bser_le (τ := 1 / (N * t)) (by positivity)
    rwa [show 1 / (1 / (N * t)) ^ 2 + 1 / (1 / (N * t)) ^ 3 = (N * t) ^ 2 + (N * t) ^ 3 by field_simp] at h
  constructor
  · simp only [ofReal_zero, zero_add, mul_one]; rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ (hpoly 1)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have h1 := fricke_FSer hb hκ hN hFE (z := (t : ℂ) * I) (by simp [ht'])
    rw [show FSer c ((t : ℂ) * I) - (omegaC c κ : ℂ) = -FSer c (frickeS N ((t : ℂ) * I)) by linear_combination h1,
      norm_neg, frickeS_mul_I hNpos.ne' ht'.ne']
    have h3 : ‖FSer c (((1 / (N * t) : ℝ) : ℂ) * I)‖ ≤ Bser (1 / (N * t)) :=
      tsum_of_norm_bounded (summable_Bser (by positivity)).hasSum fun m ↦ by
        simpa only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero] using
          norm_FSer_term_le hb m (z := ((1 / (N * t) : ℝ) : ℂ) * I) le_rfl
    linarith [hBinv ht']
  · simp only [ofReal_zero, zero_add]; refine squeeze_zero_norm' ?_ (hpoly (1 / N))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have h1 := fricke_fSer hb hκ hN hFE (z := (((1 / (N * t) : ℝ) : ℂ) * I)) (by simp; positivity)
    rw [frickeS_mul_I hNpos.ne' (by positivity), show 1 / (N * (1 / (N * t))) = t by field_simp] at h1
    have h3 : (t : ℂ) ^ 2 * fSer c ((t : ℂ) * I) = ((1 / N : ℝ) : ℂ) * fSer c (((1 / (N * t) : ℝ) : ℂ) * I) := by
      have : (N : ℂ) ≠ 0 := ofReal_ne_zero.mpr hNpos.ne'
      have : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht'.ne'
      rw [h1, mul_pow, I_sq]; push_cast; field_simp
    rw [h3, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h4 : ‖fSer c (((1 / (N * t) : ℝ) : ℂ) * I)‖ ≤ Bser (1 / (N * t)) :=
      tsum_of_norm_bounded (summable_Bser (by positivity)).hasSum fun m ↦ by
        simpa only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero] using
          norm_fSer_term_le hb m (z := ((1 / (N * t) : ℝ) : ℂ) * I) le_rfl
    exact mul_le_mul_of_nonneg_left (h4.trans (hBinv ht')) (by positivity)

lemma goodC_add_quarter {c : ℕ → ℝ} (hsupp : ∀ m : ℕ, m % 4 ≠ 1 → c m = 0) {ω r : ℝ} {β : ℂ}
    (h : GoodC c ω r β) : GoodC c ω (r + 1 / 4) (I * β) := by
  have heq : ∀ {m : ℕ}, m % 4 = 1 → ∀ z : ℂ, eF m (z + 1 / 4) = I * eF m z := fun {m} hm z ↦ by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 4 * k + 1 := ⟨m / 4, by omega⟩
    rw [eF_add, mul_comm]; congr 1; unfold eF
    rw [show 2 * (π : ℂ) * I * ((4 * k + 1 : ℕ) : ℂ) * (1 / 4) = (k : ℂ) * (2 * (π : ℂ) * I) + ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
      exp_add, exp_nat_mul_two_pi_mul_I, one_mul, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hF : ∀ z : ℂ, FSer c (z + 1 / 4) = I * FSer c z := fun z ↦ by
    unfold FSer; rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by by_cases hm : m % 4 = 1 <;> [rw [heq hm]; rw [hsupp m hm]] <;> simp [mul_left_comm]
  have hf : ∀ z : ℂ, fSer c (z + 1 / 4) = I * fSer c z := fun z ↦ by
    unfold fSer; rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by by_cases hm : m % 4 = 1 <;> [rw [heq hm]; rw [hsupp m hm]] <;> simp [mul_left_comm]
  constructor
  · rw [show (ω : ℂ) * (I * β) = I * ((ω : ℂ) * β) by ring]
    exact (h.1.const_mul I).congr fun t ↦ by rw [show ((r + 1 / 4 : ℝ) : ℂ) + (t : ℂ) * I = ((r : ℂ) + (t : ℂ) * I) + 1 / 4 by push_cast; ring, hF]
  · simpa only [mul_zero] using (h.2.const_mul I).congr fun t ↦ by
      rw [show ((r + 1 / 4 : ℝ) : ℂ) + (t : ℂ) * I = ((r : ℂ) + (t : ℂ) * I) + 1 / 4 by push_cast; ring, hf]; ring

lemma goodC_sub_quarter {c : ℕ → ℝ} (hsupp : ∀ m : ℕ, m % 4 ≠ 1 → c m = 0) {ω r : ℝ} {β : ℂ}
    (h : GoodC c ω r β) : GoodC c ω (r - 1 / 4) (-I * β) := by
  have h1 := goodC_add_quarter hsupp (goodC_add_quarter hsupp (goodC_add_quarter hsupp h))
  have hneg : ∀ r' β', GoodC c ω (r' + 1) β' → GoodC c ω r' β' := fun r' β' h' ↦ by
    have hFm : ∀ m z, eF m (z + 1) = eF m z := fun m z ↦ by
      rw [eF_add]; unfold eF
      rw [show 2 * (π : ℂ) * I * (m : ℂ) * 1 = (m : ℂ) * (2 * (π : ℂ) * I) by ring, exp_nat_mul_two_pi_mul_I, mul_one]
    have e : ∀ t : ℝ, ((r' + 1 : ℝ) : ℂ) + (t : ℂ) * I = ((r' : ℂ) + (t : ℂ) * I) + 1 := fun t ↦ by push_cast; ring
    exact ⟨h'.1.congr fun t ↦ by rw [e]; unfold FSer; exact tsum_congr fun m ↦ by rw [hFm],
      h'.2.congr fun t ↦ by rw [e]; unfold fSer; congr 1; exact tsum_congr fun m ↦ by rw [hFm]⟩
  rw [show r + 1 / 4 + 1 / 4 + 1 / 4 = r - 1 / 4 + 1 by ring, show I * (I * (I * β)) = -I * β by rw [← mul_assoc, I_mul_I]; ring] at h1
  exact hneg _ _ h1

lemma goodC_inv {c : ℕ → ℝ} (hb : ∀ m : ℕ, |c m| ≤ m) {κ N : ℝ} (hκ : 0 < κ) (hN : N * κ ^ 2 = 4 * π ^ 2)
    (hFE : ∀ t : ℝ, 0 < t → (∑' m : ℕ, c m * Real.exp (-κ * m / t)) = t ^ 2 * ∑' m : ℕ, c m * Real.exp (-κ * m * t))
    {r : ℝ} (hr : r ≠ 0) {β' : ℂ} (h : GoodC c (omegaC c κ) (-1 / (N * r)) β') :
    GoodC c (omegaC c κ) r (1 - β') := by
  have hpi := pi_pos
  have hNpos : 0 < N := by nlinarith [show 0 < κ ^ 2 by positivity, show 0 < 4 * π ^ 2 by positivity]
  set r' : ℝ := -1 / (N * r) with hr'def
  have hf_hor : ∀ {z : ℂ}, 0 < z.im → ∀ ξ : ℝ, ‖fSer c (z + (ξ : ℂ)) - fSer c z‖ ≤ 2 * π * |ξ| * Bser z.im := fun {z} hz ξ ↦ by
    unfold fSer Bser
    rw [← (summable_fSer hb (by simpa using hz)).tsum_sub (summable_fSer hb hz), ← tsum_mul_left]
    refine tsum_of_norm_bounded ((summable_Bser hz).mul_left (2 * π * |ξ|)).hasSum fun m ↦ ?_
    rw [show (c m : ℂ) * eF m (z + (ξ : ℂ)) - (c m : ℂ) * eF m z = (c m : ℂ) * eF m z * (eF m (ξ : ℂ) - 1) by rw [eF_add]; ring,
      norm_mul, norm_mul, norm_real, Real.norm_eq_abs, norm_eF]
    have hsub : ‖eF m (ξ : ℂ) - 1‖ ≤ 2 * π * m * |ξ| := by
      unfold eF; rw [show 2 * (π : ℂ) * I * (m : ℂ) * (ξ : ℂ) = I * ((2 * π * m * ξ : ℝ) : ℂ) by push_cast; ring]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq (by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]))
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (hb m) (Real.exp_pos _).le) hsub (_root_.norm_nonneg _) (by positivity)).trans
      (le_of_eq (by ring))
  have hF_hor : ∀ {z : ℂ}, 0 < z.im → ∀ ξ : ℝ,
      ‖FSer c (z + (ξ : ℂ)) - FSer c z‖ ≤ 2 * π * |ξ| * (‖fSer c z‖ + 2 * π * |ξ| * Bser z.im) := fun {z} hz ξ ↦ by
    have hB0 : 0 ≤ Bser z.im := tsum_nonneg fun _ ↦ by positivity
    have hseg : ∀ w ∈ segment ℝ z (z + (ξ : ℂ)), ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ w = z + ((θ * ξ : ℝ) : ℂ) := by
      rintro w ⟨a, b, ha, hb', hab, rfl⟩
      exact ⟨b, hb', by linarith, by rw [show a = 1 - b by linarith, real_smul, real_smul]; push_cast; ring⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := FSer c)
      (f' := fun w ↦ 2 * (π : ℂ) * I * fSer c w) (C := 2 * π * (‖fSer c z‖ + 2 * π * |ξ| * Bser z.im))
      (fun w hw ↦ by obtain ⟨θ, -, -, rfl⟩ := hseg w hw; exact (hasDerivAt_FSer hb (by simpa using hz)).hasDerivWithinAt)
      (fun w hw ↦ by
        obtain ⟨θ, hθ0, hθ1, rfl⟩ := hseg w hw
        have h1 := hf_hor hz (θ * ξ)
        have h2 : ‖fSer c (z + ((θ * ξ : ℝ) : ℂ))‖ ≤ ‖fSer c z‖ + ‖fSer c (z + ((θ * ξ : ℝ) : ℂ)) - fSer c z‖ := by
          simpa [add_sub_cancel] using norm_add_le (fSer c z) (fSer c (z + ((θ * ξ : ℝ) : ℂ)) - fSer c z)
        have h3 : |θ * ξ| ≤ |ξ| := by rw [abs_mul, abs_of_nonneg hθ0]; exact mul_le_of_le_one_left (abs_nonneg _) hθ1
        have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * π)) hB0
        rw [norm_mul, norm_mul, norm_mul, norm_I, norm_real, Real.norm_eq_abs, abs_of_pos hpi, norm_ofNat, mul_one]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (convex_segment z (z + (ξ : ℂ))) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [add_sub_cancel_left, norm_real, Real.norm_eq_abs] at hmvt; linarith
  let τ : ℝ → ℝ := fun t ↦ t / (N * (r ^ 2 + t ^ 2))
  let ξ : ℝ → ℝ := fun t ↦ t ^ 2 / (N * r * (r ^ 2 + t ^ 2))
  let z : ℝ → ℂ := fun t ↦ (r' : ℂ) + (τ t : ℂ) * I
  have hD : ∀ t : ℝ, 0 < r ^ 2 + t ^ 2 := fun t ↦ by nlinarith [pow_pos (abs_pos.mpr hr) 2, sq_abs r, sq_nonneg t]
  have hzim : ∀ t : ℝ, (z t).im = τ t := fun t ↦ by simp [z]
  have hSv : ∀ t : ℝ, frickeS N ((r : ℂ) + (t : ℂ) * I) = z t + (ξ t : ℂ) := fun t ↦ by
    have hDt := hD t; apply Complex.ext
    · have : frickeS N ((r : ℂ) + (t : ℂ) * I) = ((-(1 / N) : ℝ) : ℂ) * ((r : ℂ) + (t : ℂ) * I)⁻¹ := by
        unfold frickeS; push_cast; rw [div_eq_mul_inv, mul_inv]; ring
      rw [this, re_ofReal_mul, inv_re, normSq_apply]
      simp only [z, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, add_im, mul_im, mul_zero, mul_one, add_zero, zero_add, sub_zero, hr'def, ξ]
      field_simp; ring
    · rw [frickeS_im, normSq_apply]
      simp only [z, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, add_im, mul_im, mul_zero, mul_one, add_zero, zero_add, sub_zero, τ]; ring
  have hτpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < τ t := by
    filter_upwards [self_mem_nhdsWithin] with t ht; have ht' : 0 < t := ht; have := hD t; dsimp [τ]; positivity
  have hτ0 : Tendsto τ (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt τ 0 := ContinuousAt.div continuousAt_id (by fun_prop) (mul_ne_zero hNpos.ne' (hD 0).ne')
    simpa [τ] using hc.tendsto.mono_left nhdsWithin_le_nhds
  let C : ℝ := N * (r ^ 2 + 1) / |r|
  have hC : 0 ≤ C := by positivity
  have hξ : ∀ᶠ t in 𝓝[>] (0 : ℝ), |ξ t| ≤ C * τ t ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)] with t ht ht1
    have ht' : 0 < t := ht; have ht1' : t ≤ 1 := ht1; have hDt := hD t; have hr' : 0 < |r| := abs_pos.mpr hr
    have e : |ξ t| = N * (r ^ 2 + t ^ 2) / |r| * τ t ^ 2 := by
      dsimp [ξ, τ]; rw [abs_div, abs_mul, abs_mul, abs_of_pos hNpos, abs_of_pos hDt, abs_of_nonneg (sq_nonneg t)]; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) hNpos.le) hr'.le) (sq_nonneg _)
  have hτ' : Tendsto τ (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hτ0, hτpos⟩
  have hk1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < τ t ∧ |ξ t| ≤ C * τ t ^ 2 ∧ |ξ t| * Bser (τ t) ≤ 2 * C / τ t := by
    filter_upwards [hτpos, hτ0.eventually (eventually_le_nhds zero_lt_one), hξ] with t ha0 ha1 haξ
    have h1 : 1 / τ t ^ 2 ≤ 1 / τ t ^ 3 := one_div_le_one_div_of_le (by positivity)
      (by rw [show τ t ^ 3 = τ t ^ 2 * τ t by ring]; exact mul_le_of_le_one_right (by positivity) ha1)
    have hB : Bser (τ t) ≤ 2 / τ t ^ 3 := by linarith [Bser_le ha0, show 2 / τ t ^ 3 = 1 / τ t ^ 3 + 1 / τ t ^ 3 by ring]
    exact ⟨ha0, haξ, (mul_le_mul haξ hB (tsum_nonneg fun _ ↦ by positivity) (by positivity)).trans (le_of_eq (by field_simp))⟩
  have hpar1 : Tendsto (fun t : ℝ ↦ FSer c (z t + (ξ t : ℂ))) (𝓝[>] 0) (𝓝 ((omegaC c κ : ℂ) * β')) := by
    have h2n : Tendsto (fun t ↦ ‖(τ t : ℂ) ^ 2 * fSer c (z t)‖) (𝓝[>] 0) (𝓝 0) := by simpa [z] using (h.2.comp hτ').norm
    have hdiff : Tendsto (fun t ↦ FSer c (z t + (ξ t : ℂ)) - FSer c (z t)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using (h2n.const_mul (2 * π * C)).add (hτ0.const_mul (8 * π ^ 2 * C ^ 2)))
      filter_upwards [hk1] with t ⟨ha0, haξ, k1⟩
      have hh := hF_hor (z := z t) (by rw [hzim]; exact ha0) (ξ t); rw [hzim] at hh
      have : 0 ≤ Bser (τ t) := tsum_nonneg fun _ ↦ by positivity
      have k3 : |ξ t| * (|ξ t| * Bser (τ t)) ≤ 2 * C ^ 2 * τ t :=
        (mul_le_mul haξ k1 (by positivity) (by positivity)).trans (le_of_eq (by field_simp))
      have k5 : |ξ t| * ‖fSer c (z t)‖ ≤ C * (τ t ^ 2 * ‖fSer c (z t)‖) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right haξ (_root_.norm_nonneg _)
      nlinarith [hh, mul_le_mul_of_nonneg_left k5 (by positivity : (0 : ℝ) ≤ 2 * π),
        mul_le_mul_of_nonneg_left k3 (by positivity : (0 : ℝ) ≤ 4 * π ^ 2)]
    have hadd := hdiff.add (h.1.comp hτ'); rw [zero_add] at hadd; exact hadd.congr fun t ↦ by simp [z]
  have hpar2 : Tendsto (fun t : ℝ ↦ (τ t : ℂ) ^ 2 * fSer c (z t + (ξ t : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    have hdiff : Tendsto (fun t ↦ (τ t : ℂ) ^ 2 * (fSer c (z t + (ξ t : ℂ)) - fSer c (z t))) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hτ0.const_mul (4 * π * C))
      filter_upwards [hk1] with t ⟨ha0, _, k1⟩
      have hh := hf_hor (z := z t) (by rw [hzim]; exact ha0) (ξ t); rw [hzim] at hh
      rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
      have k2 : τ t ^ 2 * (|ξ t| * Bser (τ t)) ≤ 2 * C * τ t :=
        (mul_le_mul_of_nonneg_left k1 (sq_nonneg _)).trans (le_of_eq (by field_simp))
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (τ t)), mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hadd := hdiff.add (h.2.comp hτ'); rw [zero_add] at hadd; exact hadd.congr fun t ↦ by simp [z]; ring
  constructor
  · have h1 := (tendsto_const_nhds (x := (omegaC c κ : ℂ))).sub hpar1
    rw [show (omegaC c κ : ℂ) - (omegaC c κ : ℂ) * β' = (omegaC c κ : ℂ) * (1 - β') by ring] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hF := fricke_FSer hb hκ hN hFE (z := (r : ℂ) + (t : ℂ) * I) (by simp [Set.mem_Ioi.mp ht])
    rw [hSv t] at hF; linear_combination -hF
  · have hS0 : ContinuousAt (fun t : ℝ ↦ frickeS N ((r : ℂ) + (t : ℂ) * I)) 0 :=
      (hasDerivAt_frickeS N (by simpa using hr)).continuousAt.comp (by fun_prop)
    have hK := (ContinuousAt.mul (f := fun t : ℝ ↦ -(N : ℂ) * ((N * (r ^ 2 + t ^ 2) : ℝ) : ℂ) ^ 2)
      (by fun_prop) (hS0.pow 2)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [mul_zero] using (hK.mul hpar2).congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht; have hDt := hD t
      have hz0 : (r : ℂ) + (t : ℂ) * I ≠ 0 := by intro h0; have := congrArg im h0; simp at this; linarith
      have hf := fricke_fSer hb hκ hN hFE (frickeS_im_pos hNpos (z := (r : ℂ) + (t : ℂ) * I) (by simp [ht']))
      have hSS : frickeS N (frickeS N ((r : ℂ) + (t : ℂ) * I)) = (r : ℂ) + (t : ℂ) * I := by
        have : (N : ℂ) ≠ 0 := ofReal_ne_zero.mpr hNpos.ne'; unfold frickeS; field_simp
      rw [hSS] at hf; simp only [Pi.mul_apply, Pi.pow_apply]; rw [← hSv t, hf]
      have hτeq : (t : ℂ) ^ 2 = ((N * (r ^ 2 + t ^ 2) : ℝ) : ℂ) ^ 2 * (τ t : ℂ) ^ 2 := by
        rw [← mul_pow, ← ofReal_mul]; congr 2; dsimp [τ]; field_simp
      rw [hτeq]; ring)

noncomputable def baseC (m : ℕ) : ℝ := (cmTw m : ℝ)
noncomputable def kappa0 : ℝ := π / √8
noncomputable def omega0 : ℝ := omegaC baseC kappa0

lemma baseC_bound (m : ℕ) : |baseC m| ≤ m := by
  have h : |cmTw m| ≤ (m : ℤ) := by simpa [twCoeff] using abs_twCoeff_le 1 1 m
  unfold baseC; exact_mod_cast h

lemma baseC_supp (m : ℕ) (hm : m % 4 ≠ 1) : baseC m = 0 := by simp [baseC, cmTw, cmCoeff_eq_zero_of_mod_four_ne_one hm]
lemma kappa0_pos : 0 < kappa0 := div_pos pi_pos (Real.sqrt_pos.mpr (by norm_num))
lemma kappa0_sq : (32 : ℝ) * kappa0 ^ 2 = 4 * π ^ 2 := by unfold kappa0; rw [div_pow, sq_sqrt (by norm_num)]; ring

def Jgi : GaussianInt := ⟨0, 1⟩
lemma coe_Jgi : (Jgi : ℂ) = I := by simp [Jgi, GaussianInt.toComplex_def']

def cuspStepFn (previous : ℤ → ℕ → GaussianInt) (x : ℤ) (d : ℕ) : GaussianInt :=
  let k := (2 * x + d) / (2 * d)
  let b := x - k * d
  Jgi ^ (k % 4).toNat * (if b = 0 then 1 else if 2 * b = -(d : ℤ) then 1 - Jgi
    else 1 - previous (if b < 0 then d else -(d : ℤ)) (2 * b.natAbs))

def evalPairFn (fuel : ℕ) : ℤ → ℕ → GaussianInt :=
  Nat.rec (motive := fun _ ↦ ℤ → ℕ → GaussianInt) (fun _ _ ↦ 0) (fun _ previous ↦ cuspStepFn previous) fuel

def evalCuspFn (r : ℚ) : GaussianInt := evalPairFn r.den (4 * r.num) r.den

lemma goodC_shift_quarter {r : ℝ} {β : ℂ} (h : GoodC baseC omega0 r β) (k : ℤ) :
    GoodC baseC omega0 (r + (k : ℝ) / 4) (((Jgi ^ (k % 4).toNat : GaussianInt) : ℂ) * β) := by
  induction k using Int.induction_on with
  | zero => simpa using h
  | succ j ih =>
    have h1 := goodC_add_quarter baseC_supp ih
    rw [show r + ((j : ℤ) : ℝ) / 4 + 1 / 4 = r + (((j : ℤ) + 1 : ℤ) : ℝ) / 4 by push_cast; ring] at h1
    have hJ : I * ((Jgi ^ ((j : ℤ) % 4).toNat : GaussianInt) : ℂ) = ((Jgi ^ (((j : ℤ) + 1) % 4).toNat : GaussianInt) : ℂ) := by
      generalize hd : (j : ℤ) % 4 = d; have : 0 ≤ d := (by omega); have : d < 4 := (by omega)
      rw [show ((j : ℤ) + 1) % 4 = (d + 1) % 4 by omega]; interval_cases d <;> simp [Jgi, GaussianInt.toComplex_def', pow_succ]
    rwa [← mul_assoc, hJ] at h1
  | pred j ih =>
    have h1 := goodC_sub_quarter baseC_supp ih
    rw [show r + ((-(j : ℤ) : ℤ) : ℝ) / 4 - 1 / 4 = r + ((-(j : ℤ) - 1 : ℤ) : ℝ) / 4 by push_cast; ring] at h1
    have hJ : -I * ((Jgi ^ ((-(j : ℤ)) % 4).toNat : GaussianInt) : ℂ) = ((Jgi ^ ((-(j : ℤ) - 1) % 4).toNat : GaussianInt) : ℂ) := by
      generalize hd : (-(j : ℤ)) % 4 = d; have : 0 ≤ d := (by omega); have : d < 4 := (by omega)
      rw [show (-(j : ℤ) - 1) % 4 = (d + 3) % 4 by omega]; interval_cases d <;> simp [Jgi, GaussianInt.toComplex_def', pow_succ]
    rwa [← mul_assoc, hJ] at h1

lemma goodC_evalPair (fuel : ℕ) (x : ℤ) (d : ℕ) (hd : 0 < d) (hf : d ≤ fuel) :
    GoodC baseC omega0 ((x : ℝ) / d / 4) (evalPairFn fuel x d : ℂ) := by
  have h0 : GoodC baseC omega0 0 1 := tendsto_FSer_axis baseC_bound kappa0_pos kappa0_sq (fun _ ht ↦ theta_fe_base ht)
  induction fuel generalizing x d with
  | zero => omega
  | succ fuel ih =>
    let k : ℤ := (2 * x + d) / (2 * d); let b : ℤ := x - k * d
    have hlo : -(d : ℤ) ≤ 2 * b := by linarith [Int.ediv_mul_le (2 * x + d) (b := 2 * (d : ℤ)) (by omega)]
    have hhi : 2 * b < (d : ℤ) := by linarith [Int.lt_ediv_add_one_mul_self (2 * x + d) (b := 2 * (d : ℤ)) (by omega)]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hrat : (x : ℝ) / d / 4 = (b : ℝ) / d / 4 + (k : ℝ) / 4 := by
      rw [show (x : ℝ) = (b : ℝ) + k * d by exact_mod_cast (show x = b + k * d by dsimp [b]; ring)]; field_simp
    change GoodC baseC omega0 _ (cuspStepFn (evalPairFn fuel) x d : ℂ)
    rw [hrat]; unfold cuspStepFn; dsimp only; rw [GaussianInt.toComplex_mul]
    refine goodC_shift_quarter ?_ k
    by_cases hb0 : b = 0
    · rw [if_pos hb0]; simpa [hb0] using h0
    rw [if_neg hb0]
    by_cases hhalf : 2 * b = -(d : ℤ)
    · rw [if_pos hhalf, GaussianInt.toComplex_sub, GaussianInt.toComplex_one, coe_Jgi]
      rw [show (b : ℝ) / d / 4 = -1 / 8 by have h' : 2 * (b : ℝ) = -(d : ℝ) := (by exact_mod_cast hhalf); field_simp; linear_combination 4 * h']
      exact goodC_inv baseC_bound kappa0_pos kappa0_sq (fun _ ht ↦ theta_fe_base ht) (by norm_num)
        (by rw [show (-1 : ℝ) / (32 * (-1 / 8)) = 1 / 4 by norm_num]; simpa [omega0] using goodC_add_quarter baseC_supp h0)
    · rw [if_neg hhalf, GaussianInt.toComplex_sub, GaussianInt.toComplex_one]
      have hih := ih (if b < 0 then d else -(d : ℤ)) (2 * b.natAbs) (by omega) (by omega)
      refine goodC_inv baseC_bound kappa0_pos kappa0_sq (fun _ ht ↦ theta_fe_base ht)
        (div_ne_zero (div_ne_zero (by exact_mod_cast hb0) hdR) (by norm_num)) ?_
      have heq : (-1 : ℝ) / (32 * ((b : ℝ) / d / 4)) = ((if b < 0 then (d : ℤ) else -(d : ℤ) : ℤ) : ℝ) / (2 * b.natAbs : ℕ) / 4 := by
        have : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
        split_ifs with hneg
        · have habs : ((b.natAbs : ℕ) : ℝ) = -(b : ℝ) := by simpa using congrArg (Int.cast : ℤ → ℝ) (show (b.natAbs : ℤ) = -b by omega)
          push_cast; rw [habs]; field_simp; ring
        · have habs : ((b.natAbs : ℕ) : ℝ) = (b : ℝ) := by simpa using congrArg (Int.cast : ℤ → ℝ) (show (b.natAbs : ℤ) = b by omega)
          push_cast; rw [habs]; field_simp; ring
      rwa [heq]

lemma goodC_evalCusp (r : ℚ) : GoodC baseC omega0 (r : ℝ) (evalCuspFn r : ℂ) := by
  have h := goodC_evalPair r.den (4 * r.num) r.den r.den_pos le_rfl
  rwa [show (((4 * r.num : ℤ) : ℝ) / (r.den : ℕ) / 4) = (r : ℝ) by rw [show (r : ℝ) = (r.num : ℝ) / (r.den : ℕ) by exact_mod_cast (Rat.num_div_den r).symm]; push_cast; ring] at h

end FourierCusps

/- Section 6: Iterated Birch twist, eighth-translation, and the congruent number symbol theorem -/

section SymbolMain
open Finset
open Real (pi_pos sq_sqrt)
open scoped Real

def weightZ (p a : ℕ) : ℤ := if (a : ZMod p) = 0 then 0 else if (a : ZMod p) ^ (p / 2) = 1 then 1 else -1

lemma weightZ_eq_legendre (p : ℕ) [Fact p.Prime] (a : ℕ) : weightZ p a = legendreSym p a := by
  unfold weightZ; split_ifs with h h'
  · exact ((legendreSym.eq_zero_iff p a).mpr (by exact_mod_cast h)).symm
  · exact ((legendreSym.eq_one_iff' p h).mpr ((ZMod.euler_criterion p h).mpr h')).symm
  · exact ((legendreSym.eq_neg_one_iff' p).mpr (fun H ↦ h' ((ZMod.euler_criterion p h).mp H))).symm

lemma birch_step (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c₀ : ℕ → ℝ) (hb : ∀ m : ℕ, |c₀ m| ≤ m) {z : ℂ} (hz : 0 < z.im) :
    (∑ a : Fin p, ((legendreSym p a.val : ℤ) : ℂ) * FSer c₀ (z + (a.val : ℂ) / p)) =
      Gsum p * FSer (fun m ↦ (legendreSym p m : ℝ) * c₀ m) z := by
  have H := hasSum_sum (s := univ) fun (a : Fin p) _ ↦
    (summable_FSer hb (z := z + (a.val : ℂ) / p) (by simpa [div_natCast_im] using hz)).hasSum.mul_left ((legendreSym p a.val : ℤ) : ℂ)
  unfold FSer; rw [← H.tsum_eq, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
  have hg : ∑ a : Fin p, ((legendreSym p a.val : ℤ) : ℂ) * eF m ((a.val : ℂ) / p) = ((legendreSym p m : ℤ) : ℂ) * Gsum p := by
    have hbij : ∑ a : Fin p, ((legendreSym p a.val : ℤ) : ℂ) * eF m ((a.val : ℂ) / p) =
        ∑ t : ZMod p, chiC p t * ZMod.stdAddChar (t * (m : ZMod p)) := by
      refine sum_bij (fun a _ ↦ (a.val : ZMod p)) (fun _ _ ↦ mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by have := congrArg ZMod.val h; rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this))
        (fun x _ ↦ ⟨⟨x.val, ZMod.val_lt x⟩, mem_univ _, ZMod.natCast_zmod_val x⟩) fun a _ ↦ ?_
      have hc : ((legendreSym p a.val : ℤ) : ℂ) = chiC p (a.val : ZMod p) := by unfold chiC legendreSym; simp [MulChar.ringHomComp_apply]
      have ha : eF m ((a.val : ℂ) / p) = ZMod.stdAddChar ((a.val : ZMod p) * (m : ZMod p)) := by
        rw [← Nat.cast_mul, show ((a.val * m : ℕ) : ZMod p) = (((a.val * m : ℕ) : ℤ) : ZMod p) by push_cast; rfl, ZMod.stdAddChar_coe]
        unfold eF; congr 1; push_cast; ring
      rw [hc, ha]
    rw [hbij, chiC_mul_Gsum hp2 (m : ZMod p)]; congr 1; unfold chiC legendreSym; simp [MulChar.ringHomComp_apply]
  have h1 : ∑ a : Fin p, ((legendreSym p a.val : ℤ) : ℂ) * ((c₀ m : ℂ) / (m : ℂ) * eF m (z + (a.val : ℂ) / p)) =
      ((c₀ m : ℂ) / (m : ℂ) * eF m z) * ∑ a : Fin p, ((legendreSym p a.val : ℤ) : ℂ) * eF m ((a.val : ℂ) / p) := by
    rw [mul_sum]; exact sum_congr rfl fun a _ ↦ by rw [eF_add]; ring
  rw [h1, hg]; push_cast; ring

def twistFn {R : Type*} [Ring R] (p : ℕ) (f : ℚ → R) (r : ℚ) : R :=
  ∑ a : Fin p, (weightZ p a.val : R) * f (r + (a.val : ℚ) / p)

noncomputable def gFactor (ps : List ℕ) : ℂ := (ps.map (fun p ↦ if hp : p.Prime then @Gsum p ⟨hp⟩ else 0)).prod

lemma gFactor_ne_zero {ps : List ℕ} (h : ∀ p ∈ ps, p.Prime ∧ p ≠ 2) : gFactor ps ≠ 0 := by
  induction ps with
  | nil => simp [gFactor]
  | cons p ps ih =>
    have hp := h p (by simp); have : Fact p.Prime := ⟨hp.1⟩
    change (if hp' : p.Prime then @Gsum p ⟨hp'⟩ else 0) * gFactor ps ≠ 0
    rw [dif_pos hp.1]; exact mul_ne_zero (Gsum_ne_zero hp.2) (ih fun q hq ↦ h q (by simp [hq]))

lemma birch_foldr (ps : List ℕ) (h : ∀ p ∈ ps, p.Prime ∧ p ≠ 2) {z : ℂ} (hz : 0 < z.im) (r : ℚ) :
    ps.foldr twistFn (fun t : ℚ ↦ FSer baseC (z + (t : ℂ))) r = gFactor ps * FSer (fun m ↦ (twCoeff 1 ps.prod m : ℝ)) (z + (r : ℂ)) := by
  induction ps generalizing r with
  | nil => simp [gFactor, show (fun m ↦ (twCoeff 1 1 m : ℝ)) = baseC from funext fun m ↦ by simp [twCoeff, baseC]]
  | cons p ps ih =>
    have hp := h p (by simp); have : Fact p.Prime := ⟨hp.1⟩
    have ht : ∀ q ∈ ps, q.Prime ∧ q ≠ 2 := fun q hq ↦ h q (by simp [hq])
    rw [List.foldr_cons, twistFn]
    simp only [weightZ_eq_legendre, gFactor, List.map_cons, List.prod_cons, dif_pos hp.1]
    have H := birch_step p hp.2 (fun m ↦ (twCoeff 1 ps.prod m : ℝ)) (fun m ↦ by exact_mod_cast abs_twCoeff_le 1 ps.prod m)
      (z := z + (r : ℂ)) (by simpa using hz)
    have htw : (fun m : ℕ ↦ (legendreSym p m : ℝ) * (twCoeff 1 ps.prod m : ℝ)) = fun m : ℕ ↦ (twCoeff 1 (p * ps.prod) m : ℝ) := funext fun m ↦ by
      by_cases hm : m % 4 = 1
      · unfold twCoeff; simp only [ite_true]
        rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.quadratic_reciprocity_one_mod_four hm (hp.1.odd_of_ne_two hp.2),
          Nat.cast_mul, jacobiSym.mul_left]; push_cast; ring
      · simp [twCoeff, cmTw, cmCoeff_eq_zero_of_mod_four_ne_one hm]
    rw [htw] at H
    rw [show Gsum p * (List.map _ ps).prod * FSer (fun m ↦ (twCoeff 1 (p * ps.prod) m : ℝ)) (z + (r : ℂ)) =
        (List.map _ ps).prod * (Gsum p * FSer (fun m ↦ (twCoeff 1 (p * ps.prod) m : ℝ)) (z + (r : ℂ))) by ring, ← H, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [ih ht (r + (a.val : ℚ) / p)]; unfold gFactor; push_cast; rw [← add_assoc]; ring

lemma radial_symbol {n : ℕ} (ho : Odd n) (r : ℚ) :
    Tendsto (fun t : ℝ ↦ gFactor n.primeFactorsList * FSer (fun m ↦ (twCoeff 1 n m : ℝ)) ((t : ℂ) * I + (r : ℂ)))
      (𝓝[>] 0) (𝓝 ((omega0 : ℂ) * ((n.primeFactorsList.foldr twistFn evalCuspFn r : GaussianInt) : ℂ))) := by
  have hodd_ps : ∀ p ∈ n.primeFactorsList, p.Prime ∧ p ≠ 2 := fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactorsList hp, fun h2 ↦ ho.not_two_dvd_nat (h2 ▸ Nat.dvd_of_mem_primeFactorsList hp)⟩
  have hlim : ∀ (ps : List ℕ) (r : ℚ),
      Tendsto (fun t : ℝ ↦ ps.foldr twistFn (fun u : ℚ ↦ FSer baseC ((t : ℂ) * I + (u : ℂ))) r)
        (𝓝[>] 0) (𝓝 ((omega0 : ℂ) * ((ps.foldr twistFn evalCuspFn r : GaussianInt) : ℂ))) := fun ps ↦ by
    induction ps with
    | nil => intro u; simpa only [List.foldr_nil, add_comm ((_ : ℂ) * I), ofReal_ratCast] using (goodC_evalCusp u).1
    | cons p ps ih =>
      intro u; simp only [List.foldr_cons]; unfold twistFn; rw [map_sum, mul_sum]
      refine tendsto_finsetSum _ fun a _ ↦ ?_
      have h1 := (ih (u + (a.val : ℚ) / p)).const_mul ((weightZ p a.val : ℤ) : ℂ)
      rwa [map_mul, map_intCast, mul_left_comm]
  refine (hlim n.primeFactorsList r).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [Nat.prod_primeFactorsList ho.pos.ne'] using birch_foldr n.primeFactorsList hodd_ps (z := (t : ℂ) * I) (by simpa using ht) r

noncomputable def phase8 : ℂ := eF 1 (1 / 8)

lemma FSer_add_eighth (n : ℕ) (z : ℂ) :
    FSer (fun m ↦ (twCoeff 1 n m : ℝ)) (z + 1 / 8) = phase8 * FSer (fun m ↦ (twCoeff 4 n m : ℝ)) z := by
  unfold FSer; rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
  rw [eF_add]; unfold twCoeff cmTw; simp only [ite_true, show ¬ (4 : ℕ) = 1 by decide, ite_false]
  by_cases hm : m % 4 = 1
  · have hmod8 : ∀ d, m % 8 = d → eF m (1 / 8) = eF d (1 / 8) := fun d hd ↦ by
      have hm_eq : m = 8 * (m / 8) + d := by omega
      unfold eF; rw [show 2 * (π : ℂ) * I * (m : ℂ) * (1 / 8) =
        ((m / 8 : ℕ) : ℂ) * (2 * (π : ℂ) * I) + 2 * (π : ℂ) * I * (d : ℂ) * (1 / 8) by rw [show (m : ℂ) = 8 * ((m / 8 : ℕ) : ℂ) + (d : ℂ) by exact_mod_cast hm_eq]; ring,
        exp_add, exp_nat_mul_two_pi_mul_I, one_mul]
    rcases (show m % 8 = 1 ∨ m % 8 = 5 by omega) with h8 | h8
    · rw [hmod8 1 h8, show chi8 m = 1 by unfold chi8; simp [show m % 2 = 1 by omega, h8]]; unfold phase8; push_cast; ring
    · rw [hmod8 5 h8, show eF 5 (1 / 8) = -phase8 by
        unfold phase8 eF
        rw [show 2 * (π : ℂ) * I * ((5 : ℕ) : ℂ) * (1 / 8) = 2 * (π : ℂ) * I * ((1 : ℕ) : ℂ) * (1 / 8) + (π : ℂ) * I by norm_num; ring,
          exp_add, exp_pi_mul_I, mul_neg_one],
        show chi8 m = -1 by unfold chi8; simp [show m % 2 = 1 by omega, h8]]; push_cast; ring
  · simp [cmCoeff_eq_zero_of_mod_four_ne_one hm]

noncomputable def canL (D n : ℕ) (κ : ℝ) (s : ℂ) : ℂ :=
  mellin (fun t : ℝ ↦ ((∑' m : ℕ, (twCoeff D n m : ℝ) * Real.exp (-κ * m * t) : ℝ) : ℂ)) s * (κ : ℂ) ^ s * (Gamma s)⁻¹

lemma canL_at_one {D n : ℕ} (hD : D = 1 ∨ D = 4) (hsq : Squarefree n) (hodd : Odd n)
    {κ ε : ℝ} (hκ : 0 < κ) (hε : ε = 1 ∨ ε = -1)
    (hFE : ∀ t : ℝ, 0 < t → (∑' m : ℕ, (twCoeff D n m : ℝ) * Real.exp (-κ * m / t)) =
      ε * (t ^ 2 * ∑' m : ℕ, (twCoeff D n m : ℝ) * Real.exp (-κ * m * t)))
    {v : VariableChange ℚ} {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (v • ETw D n) L)
    (hord : meromorphicOrderAt L 1 = 0) :
    canL D n κ 1 ≠ 0 ∧ (ε = -1 → False) ∧ (ε = 1 → canL D n κ 1 = (omegaC (fun m ↦ (twCoeff D n m : ℝ)) κ : ℂ)) := by
  have hb : ∀ m : ℕ, |(twCoeff D n m : ℝ)| ≤ m := fun m ↦ by exact_mod_cast abs_twCoeff_le D n m
  have hκc : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ.ne'
  obtain ⟨hmdiff, -, hzero⟩ := mellin_of_fe hκ hb hε hFE
  have hdiff : Differentiable ℂ (canL D n κ) :=
    (hmdiff.mul (differentiable_id.const_cpow (Or.inl hκc))).mul differentiable_one_div_Gamma
  have heq : ∀ s : ℂ, 2 < s.re → canL D n κ s = L s := fun s hs ↦ by
    rw [hL.2 s (by linarith)]
    have hs0 : 0 < s.re := by linarith
    have : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs0
    have : (κ : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hκc)
    have hsum : LSeriesSummable (fun m : ℕ ↦ ((twCoeff D n m : ℝ) : ℂ)) s := by
      simpa only [ofReal_intCast] using lseriesSummable_twCoeff D n hs
    unfold canL; rw [mellin_theta_eq hκ hb hs0 hsum, cpow_neg]
    have hLs : LSeries (fun m : ℕ ↦ ((twCoeff D n m : ℝ) : ℂ)) s = (v • ETw D n).LSeries s := by
      unfold WeierstrassCurve.LSeries; congr 1; funext m; simp [LFunction_ETw hD hsq hodd v m]
    rw [hLs]; field_simp
  have h3 : meromorphicOrderAt (canL D n κ - L) 3 = ⊤ := meromorphicOrderAt_eq_top_iff.2 <|
    eventually_of_mem (nhdsWithin_le_nhds <| (isOpen_re_gt 2).mem_nhds (by norm_num)) fun s hs ↦ sub_eq_zero.2 (heq s hs)
  have h1 : canL D n κ =ᶠ[𝓝[≠] 1] L :=
    (meromorphicOrderAt_eq_top_iff.1 (not_not.1 fun hx ↦
      ((show Meromorphic (canL D n κ) from fun z ↦ (hdiff.analyticAt z).meromorphicAt).sub hL.1).exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨1, hx⟩ 3 h3)).mono
      fun s hs ↦ sub_eq_zero.1 hs
  have hne : canL D n κ 1 ≠ 0 := (hdiff.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp (meromorphicOrderAt_congr h1 ▸ hord)
  refine ⟨hne, fun hneg ↦ hne (by unfold canL; rw [hzero hneg, zero_mul, zero_mul]), fun hpos ↦ ?_⟩
  unfold canL; rw [cpow_one, Gamma_one, inv_one, mul_one, mellin_theta_one hκ hb (by simpa [hpos] using hFE)]
  unfold omegaC; push_cast; field_simp [hκc]

theorem main :
    let i : GaussianInt := ⟨0, 1⟩
    let cuspStep := fun (previous : ℤ → ℕ → GaussianInt) (x : ℤ) (d : ℕ) ↦
      let k := (2*x + d) / (2*d)
      let b := x - k*d
      i ^ (k % 4).toNat * (if b = 0 then 1 else if 2*b = -(d : ℤ) then 1-i
        else 1 - previous (if b < 0 then d else -(d : ℤ)) (2*b.natAbs))
    let cusp := fun (r : ℚ) ↦
      (Nat.rec (motive := fun _ ↦ ℤ → ℕ → GaussianInt) (fun _ _ ↦ 0)
        (fun _ previous ↦ cuspStep previous) r.den) (4*r.num) r.den
    let twist := fun (p : ℕ) (f : ℚ → GaussianInt) (r : ℚ) ↦
      ∑ a : Fin p, ((if (a.val : ZMod p) = 0 then 0
        else if (a.val : ZMod p) ^ (p/2) = 1 then 1 else -1 : ℤ) : GaussianInt) *
        f (r + (a.val : ℚ)/p)
    let symbol := fun (n : ℕ) ↦
      if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then (0 : GaussianInt)
      else if n % 2 = 0 then (n/2).primeFactorsList.foldr twist cusp (1/8)
      else n.primeFactorsList.foldr twist cusp 0
    ∀ (n : ℕ) (v : VariableChange ℚ) (L : ℂ → ℂ), Squarefree n →
      HasseWeil.HasMeromorphicContinuation
        (v • (⟨0, 0, 0, -(n : ℚ)^2, 0⟩ : WeierstrassCurve ℚ)) L →
      meromorphicOrderAt L 1 = 0 → symbol n ≠ 0 := by
  dsimp only; intro n v L hn hL hord
  have hcurve_eq : ∀ D k : ℕ, D * k ^ 2 = n ^ 2 → ETw D k = ⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ := fun D k h ↦ by
    unfold ETw; congr 1; exact_mod_cast congrArg (fun x : ℕ ↦ -(x : ℤ)) h
  have hpos_go : ∀ {D k : ℕ} (hD : D = 1 ∨ D = 4) (hksq : Squarefree k) (hko : Odd k)
      (hDk : D * k ^ 2 = n ^ 2) {κ N : ℝ} (hκ : 0 < κ) (hN : N * κ ^ 2 = 4 * π ^ 2)
      (hFE : ∀ t : ℝ, 0 < t → (∑' m : ℕ, (twCoeff D k m : ℝ) * Real.exp (-κ * m / t)) =
        t ^ 2 * ∑' m : ℕ, (twCoeff D k m : ℝ) * Real.exp (-κ * m * t))
      (r : ℚ) (ph : ℂ) (hph : ph ≠ 0)
      (hshift : ∀ z : ℂ, FSer (fun m ↦ (twCoeff 1 k m : ℝ)) (z + (r : ℂ)) = ph * FSer (fun m ↦ (twCoeff D k m : ℝ)) z),
      k.primeFactorsList.foldr twistFn evalCuspFn r ≠ 0 := fun {D k} hD hksq hko hDk {κ N} hκ hN hFE r ph hph hshift ↦ by
    rw [← hcurve_eq D k hDk] at hL
    obtain ⟨hLne, -, hval⟩ := canL_at_one hD hksq hko hκ (Or.inl rfl) (fun t ht ↦ by simpa using hFE t ht) hL hord
    have hax := ((tendsto_FSer_axis (fun m ↦ by exact_mod_cast abs_twCoeff_le D k m) hκ hN hFE).1).const_mul (gFactor k.primeFactorsList * ph)
    simp only [ofReal_zero, zero_add, mul_one] at hax
    have hid : (omega0 : ℂ) * ((k.primeFactorsList.foldr twistFn evalCuspFn r : GaussianInt) : ℂ) =
        (gFactor k.primeFactorsList * ph) * canL D k κ 1 := by
      rw [hval rfl]; exact tendsto_nhds_unique (radial_symbol hko r) (hax.congr fun t ↦ by rw [hshift]; ring)
    have hGne : gFactor k.primeFactorsList * ph ≠ 0 := mul_ne_zero (gFactor_ne_zero fun p hp ↦
      ⟨Nat.prime_of_mem_primeFactorsList hp, fun h2 ↦ hko.not_two_dvd_nat (h2 ▸ Nat.dvd_of_mem_primeFactorsList hp)⟩) hph
    exact (GaussianInt.toComplex_injective.eq_iff' GaussianInt.toComplex_zero).not.mp
      (right_ne_zero_of_mul (by rw [hid]; exact mul_ne_zero hGne hLne))
  split_ifs with hneg hev
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
    · have hko : Odd k := Nat.odd_iff.mpr (by omega)
      have hksq : Squarefree k := hn.squarefree_of_dvd ⟨2, by ring⟩
      have : (0 : ℝ) < k := by exact_mod_cast hko.pos
      rw [← hcurve_eq 4 k (by ring)] at hL
      exact ((canL_at_one (Or.inr rfl) hksq hko (κ := π / (4 * k)) (ε := -1) (by positivity) (Or.inr rfl)
        (fun t ht ↦ by rw [theta_fe_even k hksq hko ht, if_neg (by omega)]) hL hord).2.1 rfl).elim
    · have : (0 : ℝ) < n := by exact_mod_cast hodd.pos
      rw [← hcurve_eq 1 n (by ring)] at hL
      exact ((canL_at_one (Or.inl rfl) hn hodd (κ := π / (n * √8)) (ε := -1) (by positivity) (Or.inr rfl)
        (fun t ht ↦ by rw [theta_fe_odd n hn hodd ht, if_neg (by omega)]) hL hord).2.1 rfl).elim
  · set k := n / 2
    have : ¬ 4 ∣ n := Nat.squarefree_iff_prime_squarefree.mp hn 2 Nat.prime_two
    have : 2 * k = n := by omega
    have hk4 : k % 4 = 1 := by omega
    have hko : Odd k := Nat.odd_iff.mpr (by omega)
    have hksq : Squarefree k := hn.squarefree_of_dvd ⟨2, by omega⟩
    have : (0 : ℝ) < k := by exact_mod_cast hko.pos
    exact hpos_go (Or.inr rfl) hksq hko (by nlinarith) (κ := π / (4 * k)) (N := 64 * (k : ℝ) ^ 2)
      (by positivity) (by field_simp; ring) (fun t ht ↦ by simpa [hk4] using theta_fe_even k hksq hko ht)
      (1 / 8) phase8 (exp_ne_zero _) (fun z ↦ by simpa using FSer_add_eighth k z)
  · have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    have h8 : n % 8 = 1 ∨ n % 8 = 3 := by omega
    have : (0 : ℝ) < n := by exact_mod_cast hodd.pos
    exact hpos_go (Or.inl rfl) hn hodd (by ring) (κ := π / (n * √8)) (N := 32 * (n : ℝ) ^ 2)
      (by positivity) (by rw [div_pow, mul_pow, sq_sqrt (by norm_num)]; field_simp; ring)
      (fun t ht ↦ by simpa [h8] using theta_fe_odd n hn hodd ht) 0 1 one_ne_zero (fun z ↦ by simp)

end SymbolMain

end OMA_CongSymbol

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H1 :=
  OMA_CongSymbol.main
