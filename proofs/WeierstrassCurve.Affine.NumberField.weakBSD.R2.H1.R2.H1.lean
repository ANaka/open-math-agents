import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.Analysis.PSeries
import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
Absolute convergence of elliptic curve L-series over number fields for Re(s) > 3/2.

We prove `OMA_NFHasse.lseries_summable` by combining:
1. A universal trivial bound `|u_{v,k}| ≤ q_v^(3k/2)` handling finitely many small places;
2. A trivial bound `|u_{v,k}| ≤ (q_v + 1)^k` handling all higher-degree places (`f_v ≥ 2`);
3. An elementary prime-field Stepanov bound `|a_p| ≤ 31 √p` for prime `p ≥ 1000` handling
   large degree-1 places.
-/

namespace OMA_NFHasse

open NumberField IsDedekindDomain ArithmeticFunction Polynomial

section HassePart
open Finset
open NumberField.HeightOneSpectrum (one_lt_absNorm)
open Ideal (absNorm absNorm_apply absNorm_eq_pow_inertiaDeg' absNorm_dvd_absNorm_of_le
  absNorm_span_natCast)
open WeierstrassCurve (Affine localPowerSeries localEulerFactor)
open Filter
open Nat (cast_nonneg cast_pos cast_pow)

abbrev Place (K : Type*) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

section Places
open HeightOneSpectrum

lemma residueField_card_eq_absNorm {K : Type*} [Field K] [NumberField K] (v : Place K) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = absNorm v.asIdeal := by
  let Kv := v.adicCompletion K
  let Ov := v.adicCompletionIntegers K
  have hvalK : ∀ k : K, Valued.v (algebraMap K Kv k) = v.valuation K k :=
    fun k ↦ v.valuedAdicCompletion_eq_valuation' k
  let f : 𝓞 K →+* IsLocalRing.ResidueField Ov :=
    (IsLocalRing.residue _).comp (algebraMap (𝓞 K) Ov)
  have hker : RingHom.ker f = v.asIdeal := by
    ext r
    simp only [RingHom.mem_ker, f, RingHom.coe_comp, Function.comp_apply,
      IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hval : Valued.v (((algebraMap (𝓞 K) Ov r) : Kv)) = v.intValuation r := by
      rw [algebraMap_adicCompletionIntegers_apply]
      change Valued.v (algebraMap K Kv (algebraMap (𝓞 K) K r)) = _
      rw [hvalK, valuation_of_algebraMap]
    rw [hval, ← intValuation_lt_one_iff_mem]
    exact ⟨fun h ↦ lt_of_le_of_ne (v.intValuation_le_one r) h, ne_of_lt⟩
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have hopen : IsOpen {u : Kv | Valued.v (u - x.1) < 1} := by
      rw [isOpen_iff_mem_nhds]
      intro a ha
      rw [Valued.mem_nhds]
      refine ⟨1, fun b hb ↦ ?_⟩
      have hba : Valued.v (b - a) < 1 := by simpa [Valuation.restrict_lt_iff] using hb
      change Valued.v (b - x.1) < 1
      rw [show b - x.1 = (b - a) + (a - x.1) by ring]
      exact lt_of_le_of_lt (map_add_le_max Valued.v _ _) (max_lt hba ha)
    obtain ⟨z, hzx⟩ := (denseRange_algebraMap K v).exists_mem_open hopen ⟨x.1, by simp [Kv]⟩
    have hzx : Valued.v (algebraMap K Kv z - x.1) < 1 := hzx
    have hz_mem : z ∈ v.valuationSubringAtPrime K := by
      rw [valuationSubringAtPrime_eq_valuationSubring]
      change v.valuation K z ≤ 1
      rw [← hvalK, show algebraMap K Kv z = (algebraMap K Kv z - x.1) + x.1 by ring]
      exact le_trans (map_add_le_max Valued.v _ _) (max_le hzx.le x.2)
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
    change IsLocalRing.residue _ (algebraMap (𝓞 K) Ov (a * b')) = IsLocalRing.residue _ x
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, adicCompletionIntegers.isUnit_iff_valued_eq_one]
    apply ne_of_lt
    change Valued.v (algebraMap K Kv (algebraMap (𝓞 K) K (a * b')) - x.1) < 1
    rw [show algebraMap K Kv (algebraMap (𝓞 K) K (a * b')) - x.1 =
        algebraMap K Kv (algebraMap (𝓞 K) K (a * b') - z) + (algebraMap K Kv z - x.1) by
      rw [map_sub]; ring]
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
    rw [hsub, map_div₀, valuation_of_algebraMap, valuation_of_algebraMap,
      v.intValuation_eq_one_iff.mpr hb_not, div_one, intValuation_lt_one_iff_mem]
    exact v.asIdeal.mul_mem_left a hbb'
  rw [← Nat.card_congr (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv, hker,
    absNorm_apply, Submodule.cardQuot_apply]

lemma northcott_absNorm (K : Type*) [Field K] [NumberField K] :
    Northcott (fun v : Place K ↦ absNorm v.asIdeal) :=
  ⟨fun B ↦ Set.Finite.of_finite_image
    ((Ideal.finite_setOfPred_absNorm_le B).subset fun _ ⟨_, hv, hI⟩ ↦ hI ▸ hv)
    fun _ _ _ _ h ↦ HeightOneSpectrum.ext h⟩

lemma absNorm_under_prime {K : Type*} [Field K] [NumberField K]
    (v : Place K) : (absNorm (v.asIdeal.under ℤ)).Prime := by
  have : v.asIdeal.IsPrime := v.isPrime
  exact Nat.absNorm_under_prime v.asIdeal

lemma sq_under_le_absNorm_of_not_prime {K : Type*} [Field K] [NumberField K]
    (v : Place K) (hnp : ¬ (absNorm v.asIdeal).Prime) :
    (absNorm (v.asIdeal.under ℤ)) ^ 2 ≤ absNorm v.asIdeal := by
  set p := absNorm (v.asIdeal.under ℤ)
  have hp : p.Prime := absNorm_under_prime v
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := Int.liesOver_span_absNorm v.asIdeal
  have hpow : absNorm v.asIdeal = p ^ (Ideal.span {(p : ℤ)}).inertiaDeg' v.asIdeal :=
    absNorm_eq_pow_inertiaDeg' v.asIdeal hp
  set f := (Ideal.span {(p : ℤ)}).inertiaDeg' v.asIdeal
  have hq : 1 < absNorm v.asIdeal := one_lt_absNorm v
  have hf2 : 2 ≤ f := by
    by_contra hf
    interval_cases f
    · rw [hpow, pow_zero] at hq; omega
    · rw [hpow, pow_one] at hnp; exact hnp hp
  rw [hpow]
  exact Nat.pow_le_pow_right hp.pos hf2

lemma card_heightOneSpectrum_under_eq_le (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) (T : Finset (Place K))
    (hT : ∀ v ∈ T, absNorm (v.asIdeal.under ℤ) = p) :
    T.card ≤ Module.finrank ℤ (𝓞 K) := by
  have hdvd : ∀ v ∈ T, v.asIdeal ∣ Ideal.span {(p : 𝓞 K)} := by
    intro v hv
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← hT v hv]
    exact Int.absNorm_under_mem v.asIdeal
  have hprod : (∏ v ∈ T, v.asIdeal) ∣ Ideal.span {(p : 𝓞 K)} :=
    prod_dvd_of_coprime (fun u _ v _ huv ↦ Ideal.isCoprime_iff_sup_eq.mpr
      (u.isMaximal.coprime_of_ne v.isMaximal fun h ↦ huv (HeightOneSpectrum.ext h)))
      hdvd
  have hnorm_dvd := absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hprod)
  rw [map_prod, absNorm_span_natCast] at hnorm_dvd
  have hp_le : p ^ T.card ≤ ∏ v ∈ T, absNorm v.asIdeal := by
    rw [← prod_const]
    refine prod_le_prod (fun _ _ ↦ Nat.zero_le _) fun v hv ↦ ?_
    have hdiv : p ∣ absNorm v.asIdeal := by
      rw [← hT v hv]; exact Int.absNorm_under_dvd_absNorm v.asIdeal
    exact Nat.le_of_dvd (lt_trans Nat.zero_lt_one (one_lt_absNorm v)) hdiv
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp
    (hp_le.trans (Nat.le_of_dvd (pow_pos hp.pos _) hnorm_dvd))

lemma card_heightOneSpectrum_absNorm_eq_le (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) (T : Finset (Place K))
    (hT : ∀ v ∈ T, absNorm v.asIdeal = p) :
    T.card ≤ Module.finrank ℤ (𝓞 K) := by
  refine card_heightOneSpectrum_under_eq_le K p hp T fun v hv ↦ ?_
  have hdiv : absNorm (v.asIdeal.under ℤ) ∣ p := by
    rw [← hT v hv]; exact Int.absNorm_under_dvd_absNorm v.asIdeal
  have hpr := absNorm_under_prime v
  exact (hp.eq_one_or_self_of_dvd _ hdiv).resolve_left hpr.ne_one

end Places

section TrivialBound

lemma card_point_le_two_mul_add_one {F : Type*} [Field F] [Finite F]
    (W : Affine F) :
    1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have h1 : 1 ≤ Nat.card W.Point := by
    have : Nonempty W.Point := ⟨0⟩
    have : Finite W.Point := by
      let f : W.Point → Option (F × F) := fun P ↦ match P with
        | .zero => none | .some x y _ => some (x, y)
      exact Finite.of_injective f fun P Q h ↦ by
        cases P <;> cases Q <;> simp [f] at h ⊢; exact h
    exact Nat.card_pos
  refine ⟨h1, ?_⟩
  let S := univ.filter (fun p : F × F ↦ W.Equation p.1 p.2)
  let g : W.Point → Option S := fun P ↦ match P with
    | .zero => none
    | .some x y h => some ⟨(x, y), mem_filter.mpr ⟨mem_univ _, h.1⟩⟩
  have hg : Function.Injective g := fun P Q h ↦ by
    cases P <;> cases Q <;> simp [g] at h ⊢; exact h
  have hcard_le : Nat.card W.Point ≤ S.card + 1 := by
    calc Nat.card W.Point ≤ Nat.card (Option S) := Nat.card_le_card_of_injective g hg
      _ = S.card + 1 := by simp [Nat.card_eq_fintype_card]
  have hS : S.card ≤ 2 * Fintype.card F := by
    have hfib : S.card = ∑ x : F, (univ.filter (fun y : F ↦ W.Equation x y)).card := by
      have hbi : S = univ.biUnion (fun x : F ↦
          (univ.filter (fun y : F ↦ W.Equation x y)).image (fun y ↦ (x, y))) := by
        ext ⟨x, y⟩; simp [S]
      rw [hbi, card_biUnion]
      · refine sum_congr rfl fun x _ ↦ card_image_of_injective _ fun _ _ h ↦
          (Prod.mk.inj h).2
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [disjoint_left]
        intro p hp1 hp2
        simp only [mem_image] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩
        rcases hp2 with ⟨_, _, h2⟩
        exact hne (Prod.mk.inj h2).1.symm
    rw [hfib]
    calc ∑ x : F, (univ.filter (fun y : F ↦ W.Equation x y)).card
        ≤ ∑ _x : F, 2 := sum_le_sum fun x _ ↦ ?_
      _ = 2 * Fintype.card F := by simp [mul_comm]
    let T := univ.filter (fun y : F ↦ W.Equation x y)
    change T.card ≤ 2
    by_cases hT0 : T.Nonempty
    · obtain ⟨y₁, hy₁⟩ := hT0
      have heq1 : y₁ ^ 2 + W.a₁ * x * y₁ + W.a₃ * y₁ =
          x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
        have h := (mem_filter.mp hy₁).2
        rw [Affine.equation_iff] at h; exact h
      have hsub : T ⊆ {y₁, -(y₁ + W.a₁ * x + W.a₃)} := by
        intro y hy
        have heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y =
            x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
          have h := (mem_filter.mp hy).2
          rw [Affine.equation_iff] at h; exact h
        have hfac : (y - y₁) * (y + y₁ + W.a₁ * x + W.a₃) = 0 := by linear_combination heq - heq1
        rcases mul_eq_zero.mp hfac with h | h
        · rw [sub_eq_zero.mp h]; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          rw [mem_singleton]
          linear_combination h
      exact (card_le_card hsub).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT0]; simp
  have hF : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  omega

end TrivialBound

section Stepanov
open Function (iterate_succ_apply')

lemma charP_of_card_prime {F : Type*} [Field F] [Fintype F] {p : ℕ}
    (hp : p.Prime) (hcard : Fintype.card F = p) : CharP F p := by
  have hp0 : (p : F) = 0 := by
    rw [← hcard, ← nsmul_one]
    exact card_nsmul_eq_zero
  refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun ⟨k, hk⟩ ↦ by rw [hk, Nat.cast_mul, hp0, zero_mul]⟩⟩
  by_contra hndvd
  have hcop : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hndvd
  have hbez := Nat.gcd_eq_gcd_ab p n
  rw [hcop.gcd_eq_one] at hbez
  have hcast := congrArg (Int.cast (R := F)) hbez
  simp [hp0, hn] at hcast

lemma eval_iterate_derivative_mul_pow {F : Type*} [CommRing F] (x : F) :
    ∀ (n : ℕ) (P : F[X]),
      (derivative^[n] ((X - C x) ^ n * P)).eval x = (n.factorial : F) * P.eval x
  | 0, P => by simp
  | n + 1, P => by
    rw [Function.iterate_succ_apply]
    have hderiv : derivative ((X - C x) ^ (n + 1) * P) =
        (X - C x) ^ n * (C ((n + 1 : ℕ) : F) * P + (X - C x) * derivative P) := by
      rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
        mul_one, Nat.add_sub_cancel, pow_succ]
      ring
    rw [hderiv, eval_iterate_derivative_mul_pow x n]
    simp [Nat.factorial_succ, mul_comm, mul_assoc]

lemma pow_dvd_of_iterate_derivative_eval_zero {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : p.Prime) (Φ : F[X]) (x : F) :
    ∀ (m : ℕ), m ≤ p → (∀ k < m, (derivative^[k] Φ).eval x = 0) →
      (X - C x) ^ m ∣ Φ
  | 0, _, _ => by simp
  | m + 1, hm, hzero => by
    obtain ⟨Q, hQ⟩ := pow_dvd_of_iterate_derivative_eval_zero hp Φ x m (by omega)
      fun k hk ↦ hzero k (by omega)
    have hm0 := hzero m (by omega)
    rw [hQ, eval_iterate_derivative_mul_pow] at hm0
    have hfac_ne : (m.factorial : F) ≠ 0 := by
      intro h
      have hdvd : p ∣ m.factorial := (CharP.cast_eq_zero_iff F p m.factorial).mp h
      have hle : p ≤ m := (hp.dvd_factorial).mp hdvd
      omega
    have hQx : Q.eval x = 0 := (mul_eq_zero.mp hm0).resolve_left hfac_ne
    obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQx
    refine ⟨R, ?_⟩
    rw [hQ, hR, pow_succ]; ring

lemma iterate_derivative_mul_X_pow_mul_p {F : Type*} [CommRing F] {p : ℕ} [CharP F p]
    (i : ℕ) : ∀ (m : ℕ) (A : F[X]),
      derivative^[m] (A * X ^ (i * p)) = (derivative^[m] A) * X ^ (i * p)
  | 0, A => by simp
  | m + 1, A => by
    rw [iterate_succ_apply', iterate_succ_apply',
      iterate_derivative_mul_X_pow_mul_p i m A, derivative_mul, derivative_X_pow]
    have hp0 : ((i * p : ℕ) : F) = 0 := by
      rw [Nat.cast_mul, CharP.cast_eq_zero F p, mul_zero]
    simp [hp0]

noncomputable def stepT {F : Type*} [CommRing F] (f : F[X]) (h : ℕ) : ℕ → (F[X] →ₗ[F] F[X])
  | 0 => LinearMap.id
  | m + 1 =>
    let Tm := stepT f h m
    (LinearMap.mulLeft F f).comp (derivative.comp Tm) +
      (((h : F) - (m : F)) • (LinearMap.mulLeft F (derivative f)).comp Tm)

lemma stepT_spec {F : Type*} [CommRing F] (f : F[X]) (h : ℕ) (hh : 1 ≤ h) (B : F[X]) :
    ∀ m : ℕ, f ^ m * derivative^[m] (B * f ^ h) = stepT f h m B * f ^ h
  | 0 => by simp [stepT]
  | m + 1 => by
    have ih := stepT_spec f h hh B m
    have hdiff := congrArg derivative ih
    rw [derivative_mul, derivative_pow, derivative_mul, derivative_pow] at hdiff
    have hmul := congrArg (f * ·) hdiff
    have hfh : f * (f ^ (h - 1)) = f ^ h := by
      conv_rhs => rw [show h = (h - 1) + 1 by omega, pow_succ, mul_comm]
    have hL : f * (C (m : F) * f ^ (m - 1) * derivative f *
          derivative^[m] (B * f ^ h) +
          f ^ m * derivative (derivative^[m] (B * f ^ h))) =
        C (m : F) * derivative f * (stepT f h m B * f ^ h) +
          f ^ (m + 1) * derivative^[m + 1] (B * f ^ h) := by
      rw [mul_add, iterate_succ_apply']
      congr 1
      · cases m with
        | zero => simp
        | succ k =>
          rw [Nat.add_sub_cancel]
          have h1 : f * (C ((k + 1 : ℕ) : F) * f ^ k * derivative f *
              derivative^[k + 1] (B * f ^ h)) =
              C ((k + 1 : ℕ) : F) * derivative f *
                (f ^ (k + 1) * derivative^[k + 1] (B * f ^ h)) := by
            rw [pow_succ]; ring
          rw [h1, ih]
      · rw [pow_succ]; ring
    have hR : f * (derivative (stepT f h m B) * f ^ h +
          stepT f h m B * (C (h : F) * f ^ (h - 1) * derivative f)) =
        (f * derivative (stepT f h m B) +
          C (h : F) * derivative f * stepT f h m B) * f ^ h := by
      rw [mul_add]
      have h2 : f * (stepT f h m B * (C (h : F) * f ^ (h - 1) * derivative f)) =
          C (h : F) * derivative f * stepT f h m B * (f * f ^ (h - 1)) := by ring
      rw [h2, hfh]; ring
    rw [hL, hR] at hmul
    have hsub : f ^ (m + 1) * derivative^[m + 1] (B * f ^ h) =
        (f * derivative (stepT f h m B) +
          C ((h : F) - (m : F)) * derivative f * stepT f h m B) * f ^ h := by
      rw [map_sub]; linear_combination hmul
    rw [hsub]
    simp only [stepT, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.smul_apply, smul_eq_C_mul, mul_assoc]

lemma stepT_natDegree_lt {F : Type*} [Field F] (f : F[X]) (hf : f.natDegree = 3) (h D : ℕ)
    (hD : 1 ≤ D) (B : F[X]) (hB : B.natDegree < D) :
    ∀ m : ℕ, (stepT f h m B).natDegree < D + 2 * m
  | 0 => by simpa [stepT] using hB
  | m + 1 => by
    have ih := stepT_natDegree_lt f hf h D hD B hB m
    simp only [stepT, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.smul_apply, smul_eq_C_mul]
    have h1 : (f * derivative (stepT f h m B)).natDegree < D + 2 * (m + 1) := by
      by_cases hd : derivative (stepT f h m B) = 0
      · rw [hd, mul_zero, natDegree_zero]; omega
      · have hdeg := natDegree_derivative_lt (p := stepT f h m B) (by
          intro h0
          rw [eq_C_of_natDegree_eq_zero h0, derivative_C] at hd
          exact hd rfl)
        have hmul := natDegree_mul_le (p := f) (q := derivative (stepT f h m B))
        omega
    have h2 : (C ((h : F) - (m : F)) * (derivative f * stepT f h m B)).natDegree <
        D + 2 * (m + 1) := by
      have hdf : (derivative f).natDegree ≤ 2 := by
        have := Polynomial.natDegree_derivative_le f; omega
      have hmul := (natDegree_C_mul_le ((h : F) - (m : F)) _).trans
        (natDegree_mul_le (p := derivative f) (q := stepT f h m B))
      omega
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt h1 h2)

lemma natDegree_finset_sum_lt {ι F : Type*} [CommSemiring F] (S : Finset ι) (g : ι → F[X])
    {b : ℕ} (hb : 0 < b) (h : ∀ i ∈ S, (g i).natDegree < b) :
    (∑ i ∈ S, g i).natDegree < b := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hb
  | @insert a S ha ih =>
    rw [sum_insert ha]
    exact lt_of_le_of_lt (natDegree_add_le _ _)
      (max_lt (h a (Finset.mem_insert_self _ _))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

lemma natDegree_finset_sum_le {ι F : Type*} [CommSemiring F] (S : Finset ι) (g : ι → F[X])
    {b : ℕ} (h : ∀ i ∈ S, (g i).natDegree ≤ b) :
    (∑ i ∈ S, g i).natDegree ≤ b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha]
    exact (natDegree_add_le _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

lemma sum_poly_X_pow_p_natDegree {F : Type*} [Field F] {p K D : ℕ} (hDp : D ≤ p)
    (A : Fin K → F[X]) (hA : ∀ i, (A i).natDegree < D) (hne : ∃ i, A i ≠ 0) :
    let P := ∑ i : Fin K, A i * X ^ ((i : ℕ) * p)
    P ≠ 0 ∧ ∃ i0 : Fin K, P.natDegree = (i0 : ℕ) * p + (A i0).natDegree ∧ A i0 ≠ 0 := by
  classical
  intro P
  let S := univ.filter (fun i : Fin K ↦ A i ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let i0 := S.max' hSne
  have hi0_mem : i0 ∈ S := Finset.max'_mem S hSne
  have hi0_ne : A i0 ≠ 0 := (mem_filter.mp hi0_mem).2
  have hlead_ne : A i0 * X ^ ((i0 : ℕ) * p) ≠ 0 := mul_ne_zero hi0_ne (pow_ne_zero _ X_ne_zero)
  have hlead_deg : (A i0 * X ^ ((i0 : ℕ) * p)).natDegree = (i0 : ℕ) * p + (A i0).natDegree := by
    rw [natDegree_mul hi0_ne (pow_ne_zero _ X_ne_zero), natDegree_X_pow,
      add_comm]
  have hP_split : P = A i0 * X ^ ((i0 : ℕ) * p) +
      ∑ i ∈ univ.erase i0, A i * X ^ ((i : ℕ) * p) := by
    dsimp only [P]
    rw [← Finset.add_sum_erase _ _ (mem_univ i0)]
  have hrest_deg : (∑ i ∈ univ.erase i0, A i * X ^ ((i : ℕ) * p)).natDegree <
      (A i0 * X ^ ((i0 : ℕ) * p)).natDegree ∨
      ∑ i ∈ univ.erase i0, A i * X ^ ((i : ℕ) * p) = 0 := by
    by_cases h0 : ∑ i ∈ univ.erase i0, A i * X ^ ((i : ℕ) * p) = 0
    · exact Or.inr h0
    · left
      rw [hlead_deg]
      have hpos : 0 < (i0 : ℕ) * p + (A i0).natDegree := by
        by_contra hle
        have hzero : (i0 : ℕ) * p + (A i0).natDegree = 0 := by omega
        have hi0z : (i0 : ℕ) = 0 := by
          by_contra hne0
          have : 1 ≤ (i0 : ℕ) := pos_of_ne_zero hne0
          have : 1 ≤ D := by have := hA i0; omega
          nlinarith
        apply h0
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        by_cases hAj : A j = 0
        · simp [hAj]
        · have hjS : j ∈ S := mem_filter.mpr ⟨mem_univ _, hAj⟩
          have hjle : (j : ℕ) ≤ (i0 : ℕ) := Finset.le_max' S j hjS
          exact ((mem_erase.mp hj).1 (Fin.ext (by omega))).elim
      refine natDegree_finset_sum_lt _ _ hpos fun j hj ↦ ?_
      by_cases hAj : A j = 0
      · rw [hAj, zero_mul, natDegree_zero]; exact hpos
      · have hjS : j ∈ S := mem_filter.mpr ⟨mem_univ _, hAj⟩
        have hjlt : (j : ℕ) < (i0 : ℕ) := lt_of_le_of_ne (Finset.le_max' S j hjS)
          (fun h ↦ (mem_erase.mp hj).1 (Fin.ext h))
        rw [natDegree_mul hAj (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
        have hAjD := hA j
        nlinarith
  rcases hrest_deg with hlt | h0
  · have hdeg : P.natDegree = (A i0 * X ^ ((i0 : ℕ) * p)).natDegree := by
      rw [hP_split, natDegree_add_eq_left_of_natDegree_lt hlt]
    refine ⟨?_, i0, hdeg.trans hlead_deg, hi0_ne⟩
    intro hP0
    rw [hP_split] at hP0
    have hrest_eq : ∑ i ∈ univ.erase i0, A i * X ^ ((i : ℕ) * p) =
        -(A i0 * X ^ ((i0 : ℕ) * p)) := eq_neg_of_add_eq_zero_right hP0
    rw [hrest_eq, Polynomial.natDegree_neg] at hlt
    exact lt_irrefl _ hlt
  · rw [hP_split, h0, add_zero]
    exact ⟨hlead_ne, i0, hlead_deg, hi0_ne⟩

lemma stepanov_phi_ne_zero {F : Type*} [Field F] {p K D : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hD : 2 * D + 3 < p)
    (f : F[X]) (hf_deg : f.natDegree = 3) (hf0 : f ≠ 0)
    (A B : Fin K → F[X]) (hA : ∀ i, (A i).natDegree < D) (hB : ∀ i, (B i).natDegree < D)
    (hne : (∃ i, A i ≠ 0) ∨ (∃ i, B i ≠ 0)) :
    ∑ i : Fin K, (A i + B i * f ^ ((p - 1) / 2)) * X ^ ((i : ℕ) * p) ≠ 0 := by
  let P := ∑ i : Fin K, A i * X ^ ((i : ℕ) * p)
  let Q := ∑ i : Fin K, B i * X ^ ((i : ℕ) * p)
  have hrew : ∑ i : Fin K, (A i + B i * f ^ ((p - 1) / 2)) * X ^ ((i : ℕ) * p) =
      P + Q * f ^ ((p - 1) / 2) := by
    simp only [add_mul, sum_add_distrib, P, Q, sum_mul, mul_right_comm]
  rw [hrew]
  intro hzero
  have hP_eq : P = -(Q * f ^ ((p - 1) / 2)) := eq_neg_of_add_eq_zero_left hzero
  have hfh0 : f ^ ((p - 1) / 2) ≠ 0 := pow_ne_zero _ hf0
  have hP0 : P ≠ 0 := by
    rcases hne with hAne | hBne
    · exact (sum_poly_X_pow_p_natDegree (p := p) (by omega) A hA hAne).1
    · have hQ0 := (sum_poly_X_pow_p_natDegree (p := p) (by omega) B hB hBne).1
      rw [hP_eq]; exact neg_ne_zero.mpr (mul_ne_zero hQ0 hfh0)
  have hQ0 : Q ≠ 0 := by
    intro hQ
    rw [hQ, zero_mul, neg_zero] at hP_eq
    exact hP0 hP_eq
  have hAne : ∃ i, A i ≠ 0 := by
    by_contra h; push Not at h
    apply hP0; dsimp only [P]; simp [h]
  have hBne : ∃ i, B i ≠ 0 := by
    by_contra h; push Not at h
    apply hQ0; dsimp only [Q]; simp [h]
  obtain ⟨_, i0, hi0_deg, _⟩ := sum_poly_X_pow_p_natDegree (p := p) (by omega) A hA hAne
  obtain ⟨_, j0, hj0_deg, _⟩ := sum_poly_X_pow_p_natDegree (p := p) (by omega) B hB hBne
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h2h : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨k, rfl⟩ := hp_odd; omega
  have hsq : f * P ^ 2 = Q ^ 2 * f ^ p := by
    have h1 : P ^ 2 = Q ^ 2 * f ^ (p - 1) := by
      rw [hP_eq, neg_sq, mul_pow, ← pow_mul, mul_comm ((p - 1) / 2) 2, h2h]
    rw [h1, show f ^ p = f * f ^ (p - 1) by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ, mul_comm]]
    ring
  have hdeg := congrArg Polynomial.natDegree hsq
  rw [natDegree_mul hf0 (pow_ne_zero 2 hP0), natDegree_pow,
    natDegree_mul (pow_ne_zero 2 hQ0) (pow_ne_zero p hf0),
    natDegree_pow, natDegree_pow, hf_deg, hi0_deg, hj0_deg] at hdeg
  have hAi0 := hA i0
  have hBj0 := hB j0
  have hdiv : (3 + 2 * ((i0 : ℕ) * p + (A i0).natDegree)) / p =
      (2 * ((j0 : ℕ) * p + (B j0).natDegree) + p * 3) / p := congrArg (· / p) hdeg
  have hL : (3 + 2 * ((i0 : ℕ) * p + (A i0).natDegree)) / p = 2 * (i0 : ℕ) := by
    rw [show 3 + 2 * ((i0 : ℕ) * p + (A i0).natDegree) =
        (3 + 2 * (A i0).natDegree) + p * (2 * (i0 : ℕ)) by ring,
      Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt (by omega : 3 + 2 * (A i0).natDegree < p), zero_add]
  have hR : (2 * ((j0 : ℕ) * p + (B j0).natDegree) + p * 3) / p = 2 * (j0 : ℕ) + 3 := by
    rw [show 2 * ((j0 : ℕ) * p + (B j0).natDegree) + p * 3 =
        (2 * (B j0).natDegree) + p * (2 * (j0 : ℕ) + 3) by ring,
      Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt (by omega : 2 * (B j0).natDegree < p), zero_add]
  rw [hL, hR] at hdiv
  omega

lemma stepanov_exists_AB {F : Type*} [Field F] {K D M h : ℕ}
    (hD_pos : 1 ≤ D) (hdim_lt : M * (D + K + 2 * M) < 2 * K * D)
    (f : F[X]) (hf_deg : f.natDegree = 3) (ε : F) :
    ∃ A B : Fin K → F[X],
      (∀ i, (A i).natDegree < D) ∧ (∀ i, (B i).natDegree < D) ∧
      ((∃ i, A i ≠ 0) ∨ (∃ i, B i ≠ 0)) ∧
      ∀ m : ℕ, m < M →
        ∑ i : Fin K, (f ^ m * derivative^[m] (A i) + C ε * stepT f h m (B i)) *
          X ^ (i : ℕ) = 0 := by
  let N := D + K + 2 * M
  let mkPoly : (Fin D → F) →ₗ[F] F[X] :=
    { toFun := fun v ↦ ∑ j : Fin D, C (v j) * X ^ (j : ℕ)
      map_add' := fun v w ↦ by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ ↦ by simp [add_mul]
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine sum_congr rfl fun j _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, map_mul, mul_assoc] }
  have hmk_deg : ∀ v : Fin D → F, (mkPoly v).natDegree < D := fun v ↦ by
    dsimp only [mkPoly, LinearMap.coe_mk, AddHom.coe_mk]
    exact natDegree_finset_sum_lt _ _ (by omega) fun j _ ↦
      lt_of_le_of_lt ((natDegree_C_mul_le (v j) _).trans
        (by rw [natDegree_X_pow])) j.2
  have hmk_inj : Function.Injective mkPoly := fun v w hvw ↦ by
    ext j
    have hc := congrArg (fun P : F[X] ↦ P.coeff (j : ℕ)) hvw
    simp only [mkPoly, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_C_mul,
      coeff_X_pow, mul_ite, mul_one, mul_zero, Fin.val_inj, Finset.sum_ite_eq, mem_univ,
      ↓reduceIte] at hc
    exact hc
  let Rlin (m : Fin M) : ((Fin K → Fin D → F) × (Fin K → Fin D → F)) →ₗ[F] F[X] :=
    { toFun := fun ab ↦
        ∑ i : Fin K, (f ^ (m : ℕ) * derivative^[(m : ℕ)] (mkPoly (ab.1 i)) +
          C ε * stepT f h (m : ℕ) (mkPoly (ab.2 i))) * X ^ (i : ℕ)
      map_add' := fun x y ↦ by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        have hda : ∀ n (P Q : F[X]), derivative^[n] (P + Q) =
            derivative^[n] P + derivative^[n] Q := fun n ↦ by
          induction n with
          | zero => intro P Q; rfl
          | succ n ihn => intro P Q; simp [iterate_succ_apply', ihn, map_add]
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, hda]
        ring
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        have hds : ∀ n (P : F[X]), derivative^[n] (c • P) =
            c • derivative^[n] P := fun n ↦ by
          induction n with
          | zero => intro P; rfl
          | succ n ihn => intro P; simp [iterate_succ_apply', ihn, map_smul]
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, hds]
        simp only [smul_eq_C_mul]
        ring }
  let Φlin : ((Fin K → Fin D → F) × (Fin K → Fin D → F)) →ₗ[F] (Fin M → Fin N → F) :=
    LinearMap.pi fun m ↦ LinearMap.pi fun r ↦ (lcoeff F (r : ℕ)).comp (Rlin m)
  have hfin_dom : Module.finrank F ((Fin K → Fin D → F) × (Fin K → Fin D → F)) = 2 * K * D := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp; ring
  have hfin_cod : Module.finrank F (Fin M → Fin N → F) = M * N := by
    rw [Module.finrank_pi_fintype]
    simp
  have hker : ∃ w : (Fin K → Fin D → F) × (Fin K → Fin D → F), w ≠ 0 ∧ Φlin w = 0 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker Φlin
    have hr : Module.finrank F (LinearMap.range Φlin) ≤ Module.finrank F (Fin M → Fin N → F) :=
      Submodule.finrank_le _
    have hpos : 0 < Module.finrank F (LinearMap.ker Φlin) := by
      have hN : M * N < 2 * K * D := hdim_lt
      omega
    obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    exact ⟨w.1, by simpa using hw, w.2⟩
  obtain ⟨⟨a, b⟩, hab_ne, hΦ0⟩ := hker
  let A : Fin K → F[X] := fun i ↦ mkPoly (a i)
  let B : Fin K → F[X] := fun i ↦ mkPoly (b i)
  have hA_deg : ∀ i, (A i).natDegree < D := fun i ↦ hmk_deg (a i)
  have hB_deg : ∀ i, (B i).natDegree < D := fun i ↦ hmk_deg (b i)
  have hAB_ne : (∃ i, A i ≠ 0) ∨ (∃ i, B i ≠ 0) := by
    by_contra hno
    push Not at hno
    apply hab_ne
    ext i j
    · have : a i = 0 := hmk_inj (by simpa [A] using hno.1 i)
      simp [this]
    · have : b i = 0 := hmk_inj (by simpa [B] using hno.2 i)
      simp [this]
  have hdec : ∀ n (P : F[X]), P.natDegree < D →
      (derivative^[n] P).natDegree + n < D ∨ derivative^[n] P = 0 := by
    intro n
    induction n with
    | zero => intro P hP; left; simpa using hP
    | succ n ihn =>
      intro P hP
      rw [iterate_succ_apply']
      rcases ihn P hP with hlt | h0
      · by_cases hd0 : derivative (derivative^[n] P) = 0
        · exact Or.inr hd0
        · left
          have hlt' := natDegree_derivative_lt (p := derivative^[n] P)
            (fun h0 ↦ hd0 (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C]))
          omega
      · right; simp [h0]
  have hR_deg : ∀ m : Fin M, (Rlin m (a, b)).natDegree < N := fun m ↦ by
    dsimp only [Rlin, LinearMap.coe_mk, AddHom.coe_mk]
    exact natDegree_finset_sum_lt _ _ (by omega) fun i _ ↦ by
      have hi : (i : ℕ) < K := i.2
      have hm : (m : ℕ) < M := m.2
      have h1 : (f ^ (m : ℕ) * derivative^[(m : ℕ)] (mkPoly (a i))).natDegree <
          D + 2 * (m : ℕ) := by
        rcases hdec (m : ℕ) (mkPoly (a i)) (hmk_deg (a i)) with hlt | h0
        · have hfm : (f ^ (m : ℕ)).natDegree ≤ 3 * (m : ℕ) := by
            rw [natDegree_pow, hf_deg]; omega
          exact lt_of_le_of_lt natDegree_mul_le (by omega)
        · rw [h0, mul_zero, natDegree_zero]; omega
      have h2 : (C ε * stepT f h (m : ℕ) (mkPoly (b i))).natDegree < D + 2 * (m : ℕ) :=
        lt_of_le_of_lt (natDegree_C_mul_le _ _)
          (stepT_natDegree_lt f hf_deg h D hD_pos (mkPoly (b i)) (hmk_deg (b i)) (m : ℕ))
      have hadd := lt_of_le_of_lt (natDegree_add_le _ _) (max_lt h1 h2)
      have hmul := natDegree_mul_le
        (p := f ^ (m : ℕ) * derivative^[(m : ℕ)] (mkPoly (a i)) +
          C ε * stepT f h (m : ℕ) (mkPoly (b i)))
        (q := X ^ (i : ℕ))
      rw [natDegree_X_pow] at hmul
      omega
  refine ⟨A, B, hA_deg, hB_deg, hAB_ne, fun m hm ↦ ?_⟩
  have hRm0 : Rlin ⟨m, hm⟩ (a, b) = 0 := by
    ext r
    rw [coeff_zero]
    by_cases hr : r < N
    · have h0 := congrArg (fun g : Fin M → Fin N → F ↦ g ⟨m, hm⟩ ⟨r, hr⟩) hΦ0
      simpa [Φlin] using h0
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hR_deg ⟨m, hm⟩) (by omega))
  dsimp only [Rlin, LinearMap.coe_mk, AddHom.coe_mk] at hRm0
  exact hRm0

lemma stepanov_S_eps_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}
    (hp : p.Prime) (hcard : Fintype.card F = p) (hp1000 : 1000 ≤ p)
    (f : F[X]) (hf_deg : f.natDegree = 3) (hf0 : f ≠ 0)
    (ε : F) (hε : ε ^ 2 = 1) :
    2 * (univ.filter (fun x : F ↦ f.eval x ^ ((p - 1) / 2) = ε)).card ≤
      p + 30 * Nat.sqrt p := by
  have : CharP F p := charP_of_card_prime hp hcard
  let s := Nat.sqrt p
  have hs_le : s * s ≤ p := Nat.sqrt_le p
  have hp_lt : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
  have hs31 : 31 ≤ s := (Nat.le_sqrt.mpr (by decide : 31 * 31 ≤ 1000)).trans (Nat.sqrt_le_sqrt hp1000)
  let K := s
  let D := (p - 4) / 2
  let M := 2 * s - 21
  have hD_pos : 1 ≤ D := by omega
  have hM_pos : 1 ≤ M := by omega
  have hM2 : M + 21 = 2 * s := by dsimp only [M]; omega
  have h2D3 : 2 * D + 3 < p := by omega
  have hMp : M ≤ p := by nlinarith
  have hdim_lt : M * (D + K + 2 * M) < 2 * K * D := by
    have h2D_lo : p ≤ 2 * D + 5 := by omega
    have h2D_hi : 2 * D + 4 ≤ p := by omega
    have h1 : 2 * (M * (D + K + 2 * M)) < 2 * (2 * K * D) := by
      dsimp only [K]; nlinarith [hs_le, h2D_lo, h2D_hi, hM2, hs31]
    omega
  let h := (p - 1) / 2
  have hh1 : 1 ≤ h := by omega
  obtain ⟨A, B, hA_deg, hB_deg, hAB_ne, hR_zero⟩ :=
    stepanov_exists_AB (h := h) hD_pos hdim_lt f hf_deg ε
  let Φ : F[X] := ∑ i : Fin K, (A i + B i * f ^ h) * X ^ ((i : ℕ) * p)
  have hΦ_ne : Φ ≠ 0 := stepanov_phi_ne_zero hp (by omega) h2D3 f hf_deg hf0 A B hA_deg hB_deg hAB_ne
  let Sε := univ.filter (fun x : F ↦ f.eval x ^ h = ε)
  have hε_ne : ε ≠ 0 := by intro h0; rw [h0] at hε; norm_num at hε
  have hdvd_x : ∀ x ∈ Sε, (X - C x) ^ M ∣ Φ := by
    intro x hx
    have hfx_pow : f.eval x ^ h = ε := (mem_filter.mp hx).2
    have hfx_ne : f.eval x ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega)] at hfx_pow; exact hε_ne hfx_pow.symm
    have hxp : x ^ p = x := by rw [← hcard]; exact FiniteField.pow_card x
    refine pow_dvd_of_iterate_derivative_eval_zero hp Φ x M hMp fun m hm ↦ ?_
    have hRm := congrArg (Polynomial.eval x) (hR_zero m hm)
    rw [eval_zero] at hRm
    have hiter_sum : ∀ (n : ℕ) (S : Finset (Fin K)) (g : Fin K → F[X]),
        derivative^[n] (∑ i ∈ S, g i) = ∑ i ∈ S, derivative^[n] (g i) := by
      intro n S g
      induction n with
      | zero => rfl
      | succ k ihk => simp only [iterate_succ_apply', ihk, map_sum]
    have hiter_add : ∀ (n : ℕ) (P Q : F[X]),
        derivative^[n] (P + Q) =
          derivative^[n] P + derivative^[n] Q := by
      intro n P Q
      induction n with
      | zero => rfl
      | succ k ihk => simp only [iterate_succ_apply', ihk, map_add]
    have hΦ_d : f ^ m * derivative^[m] Φ =
        ∑ i : Fin K, (f ^ m * derivative^[m] (A i) +
          stepT f h m (B i) * f ^ h) * X ^ ((i : ℕ) * p) := by
      dsimp only [Φ]
      rw [hiter_sum, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [iterate_derivative_mul_X_pow_mul_p (i : ℕ) m, hiter_add,
        ← mul_assoc, mul_add, stepT_spec f h hh1 (B i) m]
    have hval : f.eval x ^ m * (derivative^[m] Φ).eval x = 0 := by
      have hev := congrArg (Polynomial.eval x) hΦ_d
      rw [eval_mul, eval_pow] at hev
      rw [hev, ← hRm]
      simp only [eval_finsetSum, eval_mul, eval_add, eval_pow, eval_X, eval_C]
      refine sum_congr rfl fun i _ ↦ ?_
      have hxip : x ^ ((i : ℕ) * p) = x ^ (i : ℕ) := by rw [mul_comm, pow_mul, hxp]
      rw [hxip, hfx_pow]; ring
    exact (mul_eq_zero.mp hval).resolve_left (pow_ne_zero m hfx_ne)
  have hprod_dvd : (∏ x ∈ Sε, (X - C x) ^ M) ∣ Φ := by
    refine prod_dvd_of_coprime ?_ hdvd_x
    intro x _ y _ hxy
    have hcop : IsCoprime (X - C x) (X - C y) := by
      refine ⟨C ((y - x)⁻¹), -C ((y - x)⁻¹), ?_⟩
      have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      have h1 : C (y - x)⁻¹ * (X - C x) + -C (y - x)⁻¹ * (X - C y) =
          C ((y - x)⁻¹ * (y - x)) := by rw [map_mul, map_sub]; ring
      rw [h1, inv_mul_cancel₀ hyx, map_one]
    exact hcop.pow
  have hdeg_le : M * Sε.card ≤ Φ.natDegree := by
    have hprod_deg : (∏ x ∈ Sε, (X - C x) ^ M).natDegree = M * Sε.card := by
      rw [natDegree_prod_of_monic _ _ (fun x _ ↦ (monic_X_sub_C x).pow M)]
      simp only [natDegree_pow, natDegree_X_sub_C, one_mul,
        sum_const, smul_eq_mul, mul_comm]
    rw [← hprod_deg]
    exact natDegree_le_of_dvd hprod_dvd hΦ_ne
  have hΦ_deg : Φ.natDegree ≤ (K + 1) * p :=
    natDegree_finset_sum_le _ _ fun i _ ↦ by
      have h1 : (A i * X ^ ((i : ℕ) * p)).natDegree ≤ (K + 1) * p := by
        refine (natDegree_mul_le).trans ?_
        rw [natDegree_X_pow]
        have := hA_deg i; have := i.2; nlinarith
      have h2 : (B i * f ^ h * X ^ ((i : ℕ) * p)).natDegree ≤ (K + 1) * p := by
        refine (natDegree_mul_le).trans ?_
        rw [natDegree_X_pow]
        have h3 : (B i * f ^ h).natDegree ≤ D + 3 * h := by
          refine (natDegree_mul_le).trans ?_
          rw [natDegree_pow, hf_deg]
          have := hB_deg i; omega
        have hi : (i : ℕ) + 1 ≤ K := i.2
        have hDh : D + 3 * h ≤ 2 * p := by dsimp only [D, h]; omega
        nlinarith
      rw [add_mul]
      exact (natDegree_add_le _ _).trans (max_le h1 h2)
  have hM_mul : M * (2 * Sε.card) ≤ M * (p + 30 * s) := by
    have h1 : 2 * (M * Sε.card) ≤ 2 * ((s + 1) * p) := by dsimp only [K] at hΦ_deg; omega
    have h2 : 2 * ((s + 1) * p) ≤ M * (p + 30 * s) := by nlinarith
    linarith
  exact Nat.le_of_mul_le_mul_left hM_mul hM_pos

lemma stepanov_weierstrass_bound {F : Type*} [Field F] [Fintype F] {p : ℕ}
    (hp : p.Prime) (hcard : Fintype.card F = p) (hp1000 : 1000 ≤ p)
    (W : Affine F) :
    |((p : ℤ) + 1 - Nat.card W.Point)| ≤ 31 * (Nat.sqrt p : ℤ) := by
  classical
  have : CharP F p := charP_of_card_prime hp hcard
  have h2ne : (2 : F) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  let inv2 : F := (2 : F)⁻¹
  let tail : F[X] := C (W.a₂ + W.a₁ ^ 2 * inv2 ^ 2) * X ^ 2 +
    C (W.a₄ + W.a₁ * W.a₃ * inv2) * X + C (W.a₆ + W.a₃ ^ 2 * inv2 ^ 2)
  let f : F[X] := X ^ 3 + tail
  have hdeg_tail : tail.natDegree < 3 := by
    have ht1 : (C (W.a₂ + W.a₁ ^ 2 * inv2 ^ 2) * X ^ 2).natDegree ≤ 2 :=
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
    have ht2 : (C (W.a₄ + W.a₁ * W.a₃ * inv2) * X).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
    have ht3 : (C (W.a₆ + W.a₃ ^ 2 * inv2 ^ 2) : F[X]).natDegree = 0 := natDegree_C _
    have h12 : (C (W.a₂ + W.a₁ ^ 2 * inv2 ^ 2) * X ^ 2 +
        C (W.a₄ + W.a₁ * W.a₃ * inv2) * X).natDegree ≤ 2 :=
      (natDegree_add_le _ _).trans (max_le ht1 (by omega))
    have h123 : tail.natDegree ≤ 2 := (natDegree_add_le _ _).trans (max_le h12 (by omega))
    omega
  have hf_deg : f.natDegree = 3 := by
    have hlt : tail.natDegree < (X ^ 3 : F[X]).natDegree := by
      rw [natDegree_X_pow]; exact hdeg_tail
    rw [show f = X ^ 3 + tail from rfl, natDegree_add_eq_left_of_natDegree_lt hlt,
      natDegree_X_pow]
  have hf0 : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hf_deg; omega
  let h := (p - 1) / 2
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h2h : 2 * h = p - 1 := by obtain ⟨k, rfl⟩ := hp_odd; dsimp only [h]; omega
  let Sp := univ.filter (fun x : F ↦ f.eval x ^ h = 1)
  let Sm := univ.filter (fun x : F ↦ f.eval x ^ h = -1)
  let S0 := univ.filter (fun x : F ↦ f.eval x = 0)
  have hsq_card : ∀ u : F,
      (univ.filter (fun y : F ↦ y ^ 2 = u)).card =
        if u = 0 then 1 else if u ^ h = 1 then 2 else 0 := by
    intro u
    split_ifs with hu0 hu1
    · subst hu0
      have : univ.filter (fun y : F ↦ y ^ 2 = 0) = {0} := by ext y; simp
      rw [this, card_singleton]
    · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have hu_unit : IsUnit u := isUnit_iff_ne_zero.mpr hu0
      obtain ⟨k, hk⟩ := hg hu_unit.unit
      have hk' : g ^ k = hu_unit.unit := hk
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          Fintype.card_units, hcard]
      have hgk : (g ^ (k * h : ℤ) : Fˣ) = 1 := by
        apply Units.ext
        rw [zpow_mul, hk', Units.val_zpow_eq_zpow_val, zpow_natCast, IsUnit.unit_spec,
          Units.val_one]
        exact hu1
      have hdvd_ord : ((p : ℤ) - 1) ∣ k * (h : ℤ) := by
        have hordZ : (orderOf g : ℤ) = (p : ℤ) - 1 := by omega
        rw [← hordZ, orderOf_dvd_iff_zpow_eq_one]
        exact hgk
      have h2k : (2 : ℤ) ∣ k := by
        obtain ⟨t, ht⟩ := hdvd_ord
        have h2hZ : (2 : ℤ) * (h : ℤ) = (p : ℤ) - 1 := by omega
        have hh_ne : (h : ℤ) ≠ 0 := by omega
        have hmul : k * (h : ℤ) = (2 * t) * (h : ℤ) := by
          rw [ht, ← h2hZ]; ring
        exact ⟨t, mul_right_cancel₀ hh_ne hmul⟩
      obtain ⟨m, rfl⟩ := h2k
      let y0 : F := (g ^ m : Fˣ)
      have hy0_sq : y0 ^ 2 = u := by
        dsimp only [y0]
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
          show m * ((2 : ℕ) : ℤ) = 2 * m by ring, hk', IsUnit.unit_spec]
      have hy0_ne : y0 ≠ 0 := Units.ne_zero _
      have hneg_ne : y0 ≠ -y0 := fun heq ↦ by
        have : (2 : F) * y0 = 0 := by linear_combination heq
        exact (mul_eq_zero.mp this).elim h2ne hy0_ne
      have hset : univ.filter (fun y : F ↦ y ^ 2 = u) = {y0, -y0} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_insert,
          mem_singleton]
        rw [← hy0_sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hset, card_pair hneg_ne]
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro y _ hy
      apply hu1
      rw [← hy, ← pow_mul, h2h]
      have hy0 : y ≠ 0 := fun h0 ↦ hu0 (by rw [← hy, h0, zero_pow (by decide)])
      rw [← hcard]
      exact FiniteField.pow_card_sub_one_eq_one y hy0
  have hpart : Sp.card + Sm.card + S0.card = p := by
    have hdisj1 : Disjoint Sp Sm := by
      rw [disjoint_left]
      intro x hx1 hx2
      have h1 := (mem_filter.mp hx1).2
      have h2 := (mem_filter.mp hx2).2
      have : (2 : F) = 0 := by linear_combination h2 - h1
      exact h2ne this
    have hdisj2 : Disjoint (Sp ∪ Sm) S0 := by
      rw [disjoint_left]
      intro x hx1 hx2
      have h0 := (mem_filter.mp hx2).2
      have h0p : f.eval x ^ h = 0 := by rw [h0, zero_pow (by omega)]
      rcases mem_union.mp hx1 with h1 | h2
      · exact one_ne_zero (h0p.symm.trans (mem_filter.mp h1).2).symm
      · exact neg_ne_zero.mpr one_ne_zero (h0p.symm.trans (mem_filter.mp h2).2).symm
    have hunion : (Sp ∪ Sm) ∪ S0 = univ := by
      ext x
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, Sp, Sm, S0]
      by_cases hfx : f.eval x = 0
      · exact Or.inr hfx
      · left
        have hpow : (f.eval x ^ h) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm h 2, h2h, ← hcard]
          exact FiniteField.pow_card_sub_one_eq_one (f.eval x) hfx
        exact sq_eq_one_iff.mp hpow
    rw [← card_union_of_disjoint hdisj1, ← card_union_of_disjoint hdisj2,
      hunion, card_univ, hcard]
  have hS0_le : S0.card ≤ 3 := by
    have hsub : S0.val ⊆ f.roots := fun x hx ↦
      (mem_roots hf0).mpr (mem_filter.mp (Finset.mem_val.mp hx)).2
    calc S0.card = S0.val.card := rfl
      _ ≤ f.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset S0.nodup).mpr hsub)
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ = 3 := hf_deg
  have haff_eq : ∀ x y : F, W.Equation x y ↔ (y + (W.a₁ * x + W.a₃) * inv2) ^ 2 = f.eval x := by
    intro x y
    rw [Affine.equation_iff]
    have h2inv : (2 : F) * inv2 = 1 := mul_inv_cancel₀ h2ne
    have hsq_id : (y + (W.a₁ * x + W.a₃) * inv2) ^ 2 =
        y ^ 2 + W.a₁ * x * y + W.a₃ * y +
          W.a₁ ^ 2 * inv2 ^ 2 * x ^ 2 + W.a₁ * W.a₃ * inv2 * x + W.a₃ ^ 2 * inv2 ^ 2 := by
      linear_combination (W.a₁ * x * y + W.a₃ * y + W.a₁ * W.a₃ * inv2 * x) * h2inv
    simp only [f, tail, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    rw [hsq_id]
    constructor <;> intro heq <;> linear_combination heq
  let Aset := univ.filter (fun q : F × F ↦ W.Equation q.1 q.2)
  have hAset_card : Aset.card = 2 * Sp.card + S0.card := by
    have hfib : Aset = univ.biUnion (fun x : F ↦
        (univ.filter (fun y : F ↦ W.Equation x y)).image (fun y ↦ (x, y))) := by
      ext ⟨x, y⟩; simp [Aset]
    rw [hfib, card_biUnion]
    · have hrow : ∀ x : F,
          ((univ.filter (fun y : F ↦ W.Equation x y)).image (fun y ↦ (x, y))).card =
            if f.eval x = 0 then 1 else if f.eval x ^ h = 1 then 2 else 0 := by
        intro x
        rw [card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
        let sh : F ≃ F := Equiv.addRight ((W.a₁ * x + W.a₃) * inv2)
        have hbij : (univ.filter (fun y : F ↦ W.Equation x y)).card =
            (univ.filter (fun Y : F ↦ Y ^ 2 = f.eval x)).card := by
          refine card_bij (fun y _ ↦ sh y) ?_ ?_ ?_
          · intro y hy
            rw [mem_filter] at hy ⊢
            exact ⟨mem_univ _, (haff_eq x y).mp hy.2⟩
          · intro _ _ _ _ h; exact sh.injective h
          · intro Y hY
            refine ⟨sh.symm Y, ?_, sh.apply_symm_apply Y⟩
            rw [mem_filter] at hY ⊢
            refine ⟨mem_univ _, (haff_eq x _).mpr ?_⟩
            simpa [sh] using hY.2
        rw [hbij, hsq_card]
      rw [sum_congr rfl fun x _ ↦ hrow x]
      have hsplit : ∑ x : F, (if f.eval x = 0 then 1 else if f.eval x ^ h = 1 then 2 else 0) =
          ∑ x : F, (if f.eval x = 0 then 1 else 0) +
            ∑ x : F, (if f.eval x ^ h = 1 then 2 else 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun x _ ↦ ?_
        by_cases hx0 : f.eval x = 0
        · rw [hx0, zero_pow (by omega)]; simp
        · simp [hx0]
      rw [hsplit, sum_boole, sum_ite]
      simp only [sum_const, smul_eq_mul, Nat.cast_id]
      change S0.card + Sp.card * 2 = 2 * Sp.card + S0.card
      omega
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro q hq1 hq2
      simp only [mem_image] at hq1 hq2
      rcases hq1 with ⟨_, _, rfl⟩
      rcases hq2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  let Nset := univ.filter (fun q : F × F ↦ W.Nonsingular q.1 q.2)
  have hpt_eq : Nat.card W.Point = Nset.card + 1 := by
    let e : W.Point ≃ Option Nset :=
      { toFun := fun P ↦ match P with
          | .zero => none
          | .some x y h => some ⟨(x, y), mem_filter.mpr ⟨mem_univ _, h⟩⟩
        invFun := fun o ↦ match o with
          | none => .zero
          | some ⟨(x, y), h⟩ => .some x y (mem_filter.mp h).2
        left_inv := fun P ↦ by cases P <;> rfl
        right_inv := fun o ↦ by rcases o with _ | ⟨⟨x, y⟩, h⟩ <;> rfl }
    rw [Nat.card_congr e]
    simp [Nat.card_eq_fintype_card]
  have hN_le : Nset.card ≤ Aset.card :=
    card_le_card fun q hq ↦ mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp hq).2.1⟩
  have hA_sub_N : (Aset \ Nset).card ≤ S0.card := by
    have hsub : Aset \ Nset ⊆ S0.image (fun x ↦ (x, -(W.a₁ * x + W.a₃) * inv2)) := by
      intro ⟨x, y⟩ hq
      rw [Finset.mem_sdiff, mem_filter, mem_filter] at hq
      obtain ⟨⟨_, heq⟩, hnotns⟩ := hq
      have hns : ¬ W.Nonsingular x y := fun h ↦ hnotns ⟨mem_univ _, h⟩
      rw [Affine.nonsingular_iff'] at hns
      have hy_der : 2 * y + W.a₁ * x + W.a₃ = 0 := by
        by_contra hne
        exact hns ⟨heq, Or.inr hne⟩
      have hy_eq : y = -(W.a₁ * x + W.a₃) * inv2 := by
        linear_combination inv2 * hy_der - y * (mul_inv_cancel₀ h2ne)
      have hfx : f.eval x = 0 := by
        have h1 := (haff_eq x y).mp heq
        rw [hy_eq] at h1
        have h0 : -(W.a₁ * x + W.a₃) * inv2 + (W.a₁ * x + W.a₃) * inv2 = 0 := by ring
        rw [h0, zero_pow (by decide)] at h1
        exact h1.symm
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hfx⟩,
        Prod.ext rfl hy_eq.symm⟩
    exact (card_le_card hsub).trans card_image_le
  have hA_le : Aset.card ≤ Nset.card + S0.card := by
    have h1 := card_sdiff_add_card_inter Aset Nset
    have h2 : (Aset ∩ Nset).card ≤ Nset.card := card_le_card inter_subset_right
    omega
  have hSp := stepanov_S_eps_bound hp hcard hp1000 f hf_deg hf0 1 (by simp)
  have hSm := stepanov_S_eps_bound hp hcard hp1000 f hf_deg hf0 (-1) (by simp)
  change 2 * Sp.card ≤ p + 30 * Nat.sqrt p at hSp
  change 2 * Sm.card ≤ p + 30 * Nat.sqrt p at hSm
  have hs31 : 31 ≤ Nat.sqrt p :=
    (Nat.le_sqrt.mpr (by decide : 31 * 31 ≤ 1000)).trans (Nat.sqrt_le_sqrt hp1000)
  rw [abs_le, hpt_eq]
  constructor <;> omega

end Stepanov

section EulerProductSummable
open Real (rpow_nonneg rpow_pos_of_pos rpow_natCast rpow_mul rpow_sub rpow_neg rpow_one
  rpow_le_rpow rpow_lt_rpow_of_exponent_lt sqrt exp add_one_le_exp exp_sum exp_le_exp
  sqrt_eq_rpow sq_sqrt summable_nat_rpow_inv)
open PowerSeries (coeff_mk invOfUnit mul_invOfUnit)

lemma invOfUnit_real_bound (a b : ℤ) (A q R : ℝ) (hA : |(a : ℝ)| ≤ A) (hb : |(b : ℝ)| ≤ q)
    (hA0 : 0 ≤ A) (hq0 : 0 ≤ q) (hR : 0 < R) (hquad : A * R + q ≤ R ^ 2) :
    let P : Polynomial ℤ := 1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2
    let g : PowerSeries ℤ := invOfUnit (P : PowerSeries ℤ) 1
    g.constantCoeff = 1 ∧ ∀ k, |(g.coeff k : ℝ)| ≤ R ^ k := by
  intro P g
  have hP0 : PowerSeries.constantCoeff (P : PowerSeries ℤ) = 1 := by simp [P]
  have hmul : (P : PowerSeries ℤ) * g = 1 := mul_invOfUnit (P : PowerSeries ℤ) 1 hP0
  have hPcoeff : ∀ j, (P : PowerSeries ℤ).coeff j =
      if j = 0 then 1 else if j = 1 then -a else if j = 2 then b else 0 := by
    intro j
    rw [coeff_coe]
    rcases j with _ | _ | _ | j <;>
      simp only [P, coeff_add, coeff_sub, coeff_one,
        coeff_C_mul, coeff_X, coeff_X_pow] <;> simp
  have hg0 : g.coeff 0 = 1 := by
    have h := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, hP0, one_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff] at h
    exact h
  have hg1 : g.coeff 1 = a := by
    have h := congrArg (PowerSeries.coeff 1) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      sum_singleton, hPcoeff 0, hPcoeff 1, hg0] at h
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
    · rw [hg1, pow_one]
      exact hA.trans (by nlinarith)
    · rw [hg_rec, Int.cast_sub, Int.cast_mul, Int.cast_mul]
      have h1 := ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      calc |(a : ℝ) * (g.coeff (k + 1) : ℝ) - (b : ℝ) * (g.coeff k : ℝ)|
          ≤ |(a : ℝ)| * |(g.coeff (k + 1) : ℝ)| + |(b : ℝ)| * |(g.coeff k : ℝ)| := by
            rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
        _ ≤ A * R ^ (k + 1) + q * R ^ k :=
            add_le_add (mul_le_mul hA h1 (abs_nonneg _) hA0) (mul_le_mul hb h2 (abs_nonneg _) hq0)
        _ = (A * R + q) * R ^ k := by rw [pow_succ]; ring
        _ ≤ R ^ 2 * R ^ k := mul_le_mul_of_nonneg_right hquad (pow_nonneg hR.le k)
        _ = R ^ (k + 2) := by rw [← pow_add, add_comm]

lemma localPowerSeries_poly {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (v : Place K) :
    let q := absNorm v.asIdeal
    ∃ a b : ℤ, |(a : ℝ)| ≤ (q : ℝ) ∧ |(b : ℝ)| ≤ (q : ℝ) ∧
      ((q.Prime ∧ 1000 ≤ q) → |(a : ℝ)| ≤ 31 * sqrt q) ∧
      (E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) =
        1 - C a * X + C b * X ^ 2 := by
  intro q
  let Ov := v.adicCompletionIntegers K
  let RF := IsLocalRing.ResidueField Ov
  have hq_card : Nat.card RF = q := residueField_card_eq_absNorm v
  have hq : 2 ≤ q := one_lt_absNorm v
  have : Finite RF := Nat.finite_of_card_ne_zero (by omega)
  have hsq1 : (1 : ℝ) ≤ sqrt q := by
    rw [Real.le_sqrt (by norm_num) (cast_nonneg _)]; norm_num; exact_mod_cast (by omega : 1 ≤ q)
  dsimp only [WeierstrassCurve.localPolynomial]
  split_ifs
  · let W := ((E.baseChange (v.adicCompletion K)).minimal Ov).reduction Ov
    refine ⟨(q : ℤ) + 1 - Nat.card W.toAffine.Point, (q : ℤ), ?_, ?_, ?_, by simp [W, Ov, RF, hq_card]⟩
    · have hpt := card_point_le_two_mul_add_one W.toAffine
      rw [hq_card] at hpt; rw [abs_le]
      have h1 : (1 : ℝ) ≤ (Nat.card W.toAffine.Point : ℝ) := by exact_mod_cast hpt.1
      have h2 : (Nat.card W.toAffine.Point : ℝ) ≤ 2 * (q : ℝ) + 1 := by exact_mod_cast hpt.2
      push_cast; constructor <;> linarith
    · rw [Int.cast_natCast, abs_of_nonneg (cast_nonneg q)]
    · rintro ⟨hp, hp1000⟩
      let _ : Fintype RF := Fintype.ofFinite _
      have hfc : Fintype.card RF = q := by rw [← Nat.card_eq_fintype_card]; exact hq_card
      have hstR : |(((q : ℤ) + 1 - Nat.card W.toAffine.Point : ℤ) : ℝ)| ≤ 31 * (Nat.sqrt q : ℝ) := by
        exact_mod_cast stepanov_weierstrass_bound hp hfc hp1000 W.toAffine
      have hsq : (Nat.sqrt q : ℝ) ≤ sqrt q := by
        rw [Real.le_sqrt (cast_nonneg _) (cast_nonneg _), sq]; exact_mod_cast Nat.sqrt_le q
      exact hstR.trans (by linarith)
  · exact ⟨1, 0, by simp; exact_mod_cast (by omega : 1 ≤ q), by simp, fun _ ↦ by simp; linarith, by simp⟩
  · exact ⟨-1, 0, by simp; exact_mod_cast (by omega : 1 ≤ q), by simp,
      fun _ ↦ by simp; linarith, by simp [sub_neg_eq_add]⟩
  · exact ⟨0, 0, by simp, by simp, fun _ ↦ by simp, by simp⟩

lemma finset_sum_mul_le {f g : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (N : ℕ) (σ : ℝ) :
    ∑ n ∈ Icc 1 N, (f * g) n / (n : ℝ) ^ σ ≤
      (∑ a ∈ Icc 1 N, f a / (a : ℝ) ^ σ) *
        (∑ b ∈ Icc 1 N, g b / (b : ℝ) ^ σ) := by
  rw [Finset.sum_mul_sum, ← sum_product']
  have hstep : ∀ n ∈ Icc 1 N,
      (f * g) n / (n : ℝ) ^ σ =
        ∑ p ∈ n.divisorsAntidiagonal, (f p.1 / (p.1 : ℝ) ^ σ) * (g p.2 / (p.2 : ℝ) ^ σ) := by
    intro n _
    rw [ArithmeticFunction.mul_apply, Finset.sum_div]
    refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    rw [← hprod, Nat.cast_mul, Real.mul_rpow (cast_nonneg _) (cast_nonneg _),
      mul_div_mul_comm]
  rw [sum_congr rfl hstep, ← sum_biUnion]
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦
      mul_nonneg (div_nonneg (hf _) (rpow_nonneg (cast_nonneg _) _))
        (div_nonneg (hg _) (rpow_nonneg (cast_nonneg _) _))
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨n, hn, hpn⟩ := hp
    obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hpn
    have hnN : n ≤ N := (mem_Icc.mp hn).2
    have hp1 : 0 < p.1 := pos_of_ne_zero fun h ↦ by simp [h] at hprod; exact hn0 hprod.symm
    have hp2 : 0 < p.2 := pos_of_ne_zero fun h ↦ by simp [h] at hprod; exact hn0 hprod.symm
    exact Finset.mem_product.mpr ⟨mem_Icc.mpr ⟨hp1, by nlinarith⟩,
      mem_Icc.mpr ⟨hp2, by nlinarith⟩⟩
  · intro m _ n _ hmn
    change Disjoint _ _
    rw [disjoint_left]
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
    rw [prod_insert ha, prod_insert ha, ArithmeticFunction.mul_apply,
      ArithmeticFunction.mul_apply, Int.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ ↦ ?_)
    rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (hM a p.1) (ih p.2) (abs_nonneg _) (le_trans (abs_nonneg _) (hM a p.1))

lemma finset_sum_prod_le {ι : Type*} (S : Finset ι) (M : ι → ArithmeticFunction ℝ)
    (hM : ∀ i n, 0 ≤ M i n) (N : ℕ) (σ : ℝ) :
    ∑ n ∈ Icc 1 N, (∏ i ∈ S, M i) n / (n : ℝ) ^ σ ≤
      ∏ i ∈ S, ∑ n ∈ Icc 1 N, M i n / (n : ℝ) ^ σ := by
  classical
  have hprod_nonneg : ∀ (T : Finset ι) n, 0 ≤ (∏ i ∈ T, M i) n := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro n; rcases n with _ | _ | n <;> simp
    | @insert a T ha ih =>
      intro n
      rw [prod_insert ha, ArithmeticFunction.mul_apply]
      exact sum_nonneg fun p _ ↦ mul_nonneg (hM a p.1) (ih p.2)
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty]
    by_cases hN : 1 ≤ N
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro b _ hb; simp [ArithmeticFunction.one_apply_ne hb]
      · intro h; exact (h (mem_Icc.mpr ⟨le_rfl, hN⟩)).elim
    · have : N = 0 := by omega
      subst this; simp
  | @insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha]
    refine (finset_sum_mul_le (hM a) (hprod_nonneg S) N σ).trans ?_
    exact mul_le_mul_of_nonneg_left ih
      (sum_nonneg fun n _ ↦ div_nonneg (hM a n) (rpow_nonneg (cast_nonneg _) _))

lemma geom_factor_bound (q : ℕ) (hq : 1 < q) (R x : ℝ) (hR0 : 0 ≤ R)
    (hr_lt : R / (q : ℝ) ^ x < 1) (N : ℕ) :
    let Mv : ArithmeticFunction ℝ := ofPowerSeries q (PowerSeries.mk fun k ↦ R ^ k)
    ∑ n ∈ Icc 1 N, Mv n / (n : ℝ) ^ x ≤ (1 - R / (q : ℝ) ^ x)⁻¹ := by
  classical
  intro Mv
  let r : ℝ := R / (q : ℝ) ^ x
  have hr0 : 0 ≤ r := div_nonneg hR0 (rpow_nonneg (cast_nonneg _) _)
  have hM_nonneg : ∀ n, 0 ≤ Mv n := fun n ↦ by
    dsimp only [Mv]
    rw [ofPowerSeries_apply hq]
    by_cases hn : ∃ k, q ^ k = n
    · obtain ⟨k, rfl⟩ := hn
      rw [(Nat.pow_right_injective hq).extend_apply, coeff_mk]; positivity
    · rw [Function.extend_apply' _ _ _ hn]; simp
  have hsum_le : ∑ n ∈ Icc 1 N, Mv n / (n : ℝ) ^ x ≤ ∑ k ∈ range (N + 1), r ^ k := by
    calc ∑ n ∈ Icc 1 N, Mv n / (n : ℝ) ^ x
        = ∑ n ∈ (Icc 1 N).filter (fun n ↦ ∃ k, q ^ k = n), Mv n / (n : ℝ) ^ x := by
          rw [sum_filter]
          refine sum_congr rfl fun n _ ↦ ?_
          split_ifs with hn
          · rfl
          · dsimp only [Mv]; rw [ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn]; simp
      _ ≤ ∑ n ∈ (range (N + 1)).image (fun k ↦ q ^ k), Mv n / (n : ℝ) ^ x := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ ↦
            div_nonneg (hM_nonneg n) (rpow_nonneg (cast_nonneg _) _)
          intro n hn
          rw [mem_filter, mem_Icc] at hn
          obtain ⟨⟨_, hnN⟩, k, rfl⟩ := hn
          exact mem_image.mpr ⟨k, mem_range.mpr (by
            have := Nat.lt_pow_self hq (n := k); omega), rfl⟩
      _ = ∑ k ∈ range (N + 1), Mv (q ^ k) / ((q ^ k : ℕ) : ℝ) ^ x :=
          sum_image fun _ _ _ _ h ↦ Nat.pow_right_injective hq h
      _ = ∑ k ∈ range (N + 1), r ^ k := by
          refine sum_congr rfl fun k _ ↦ ?_
          dsimp only [Mv, r]
          rw [ofPowerSeries_apply_pow hq, coeff_mk, cast_pow,
            ← rpow_natCast (q : ℝ) k, ← rpow_mul (cast_nonneg q),
            mul_comm (k : ℝ) x, rpow_mul (cast_nonneg q),
            rpow_natCast, div_pow]
  have hpos : 0 < 1 - r := by linarith
  refine hsum_le.trans ?_
  rw [inv_eq_one_div, le_div_iff₀ hpos, geom_sum_mul_neg]
  linarith [pow_nonneg hr0 (N + 1)]

theorem lseries_summable
    (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (x : ℝ) (hx : 3 / 2 < x) :
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) x := by
  classical
  let q : Place K → ℕ := fun v ↦ absNorm v.asIdeal
  let ps : Place K → PowerSeries ℤ := fun v ↦
    (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let ef : Place K → ArithmeticFunction ℤ := fun v ↦ ofPowerSeries (q v) (ps v)
  have hL_eq : E.LFunction = eulerProduct ef := by
    dsimp only [WeierstrassCurve.LFunction, localEulerFactor, ef, q, ps]
    congr 1; ext v; rw [residueField_card_eq_absNorm v]
  have : Northcott q := northcott_absNorm K
  have hps0 : ∀ v, (ps v).constantCoeff = 1 := fun v ↦ by
    obtain ⟨a, b, ha, hb, _, hpoly⟩ := localPowerSeries_poly E v
    have hqv : 2 ≤ q v := one_lt_absNorm v
    dsimp only [ps, localPowerSeries]
    rw [hpoly]
    exact (invOfUnit_real_bound a b (q v) (q v) ((q v : ℝ) + 1) ha hb (cast_nonneg _)
      (cast_nonneg _) (by positivity) (by nlinarith)).1
  have hconv := tendsTo_eulerProduct_ofPowerSeries q ps hps0
  -- Choose threshold Q0 ≥ 1000 so that for all n ≥ Q0:
  --   (n + 1) / n^x ≤ 1/2 and 32 * √n / n^x ≤ 1/2
  have htend1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 - x)) atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < x - 1 / 2)).comp tendsto_natCast_atTop_atTop).congr
      fun n ↦ by change (n : ℝ) ^ (-(x - 1 / 2)) = (n : ℝ) ^ (1 / 2 - x); congr 1; ring
  have htend2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - x)) atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < x - 1)).comp tendsto_natCast_atTop_atTop).congr
      fun n ↦ by change (n : ℝ) ^ (-(x - 1)) = (n : ℝ) ^ (1 - x); congr 1; ring
  have hevQ : ∀ᶠ n : ℕ in atTop,
      1000 ≤ n ∧ 32 * (n : ℝ) ^ (1 / 2 - x) ≤ 1 / 2 ∧ 2 * (n : ℝ) ^ (1 - x) ≤ 1 / 2 := by
    have h1 := (htend1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64)))
    have h2 := (htend2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    filter_upwards [eventually_ge_atTop 1000, h1, h2] with n hn h1n h2n
    exact ⟨hn, by linarith, by linarith⟩
  obtain ⟨Q0, hQ0⟩ := eventually_atTop.mp hevQ
  -- Choice of R v for each place v
  let R : Place K → ℝ := fun v ↦
    if q v < Q0 then (q v : ℝ) ^ (3 / 2 : ℝ)
    else if (q v).Prime then 32 * sqrt (q v)
    else (q v : ℝ) + 1
  have hR_pos : ∀ v, 0 < R v := fun v ↦ by
    have hqv : 1 < q v := one_lt_absNorm v
    dsimp only [R]; split_ifs <;> positivity
  have hps_R : ∀ v k, |((ps v).coeff k : ℝ)| ≤ (R v) ^ k := by
    intro v k
    obtain ⟨a, b, ha, hb, hst, hpoly⟩ := localPowerSeries_poly E v
    have hqv : 2 ≤ q v := one_lt_absNorm v
    have hqR : (2 : ℝ) ≤ (q v : ℝ) := by exact_mod_cast hqv
    dsimp only [ps, localPowerSeries]
    rw [hpoly]
    dsimp only [R]
    split_ifs with hsmall hpr
    · refine (invOfUnit_real_bound a b (q v) (q v) ((q v : ℝ) ^ (3 / 2 : ℝ)) ha hb
        (cast_nonneg _) (cast_nonneg _) (by positivity) ?_).2 k
      have hqpos : (0 : ℝ) < (q v : ℝ) := by positivity
      have hsq : ((q v : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (q v : ℝ) ^ 3 := by
        rw [← rpow_natCast _ 2, ← rpow_mul hqpos.le]
        norm_num
      have h32_le : (q v : ℝ) ^ (3 / 2 : ℝ) ≤ (q v : ℝ) ^ 2 - 1 := by
        have hsq1 : ((q v : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ ((q v : ℝ) ^ 2 - 1) ^ 2 := by
          rw [hsq]; nlinarith
        have hnn1 : 0 ≤ (q v : ℝ) ^ 2 - 1 := by nlinarith
        have hnn2 : 0 ≤ (q v : ℝ) ^ (3 / 2 : ℝ) := rpow_nonneg hqpos.le (3 / 2 : ℝ)
        nlinarith
      rw [hsq]; nlinarith
    · have hqQ0 : Q0 ≤ q v := Nat.le_of_not_lt hsmall
      have hq1000 : 1000 ≤ q v := (hQ0 (q v) hqQ0).1
      have ha' : |(a : ℝ)| ≤ 31 * sqrt (q v) := hst ⟨hpr, hq1000⟩
      refine (invOfUnit_real_bound a b (31 * sqrt (q v)) (q v) (32 * sqrt (q v)) ha' hb
        (by positivity) (cast_nonneg _) (by positivity) ?_).2 k
      have hsq : sqrt (q v) ^ 2 = (q v : ℝ) := sq_sqrt (cast_nonneg _)
      nlinarith [hsq]
    · refine (invOfUnit_real_bound a b (q v) (q v) ((q v : ℝ) + 1) ha hb
        (cast_nonneg _) (cast_nonneg _) (by positivity) (by nlinarith)).2 k
  let M : Place K → ArithmeticFunction ℝ := fun v ↦
    ofPowerSeries (q v) (PowerSeries.mk fun k ↦ (R v) ^ k)
  have hM_nonneg : ∀ v n, 0 ≤ M v n := fun v n ↦ by
    have hqv : 1 < q v := one_lt_absNorm v
    dsimp only [M]; rw [ofPowerSeries_apply hqv]
    by_cases hn : ∃ k, (q v) ^ k = n
    · obtain ⟨k, rfl⟩ := hn
      rw [(Nat.pow_right_injective hqv).extend_apply, coeff_mk]
      exact pow_nonneg (hR_pos v).le k
    · rw [Function.extend_apply' _ _ _ hn]; simp
  have hM_bound : ∀ v n, |(ef v n : ℝ)| ≤ M v n := fun v n ↦ by
    have hqv : 1 < q v := one_lt_absNorm v
    dsimp only [ef, M]; rw [ofPowerSeries_apply hqv, ofPowerSeries_apply hqv]
    by_cases hn : ∃ k, (q v) ^ k = n
    · obtain ⟨k, rfl⟩ := hn
      rw [(Nat.pow_right_injective hqv).extend_apply, (Nat.pow_right_injective hqv).extend_apply,
        coeff_mk]
      exact hps_R v k
    · rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn]; simp
  -- Bound each of the 3 regimes of places
  let S0 : Finset (Place K) := ((northcott_absNorm K).1 Q0).toFinset
  have hS0_mem : ∀ v, q v < Q0 → v ∈ S0 := fun v hv ↦
    (Set.Finite.mem_toFinset _).mpr (Nat.le_of_lt hv)
  have hsmall_lt1 : ∀ v, (q v : ℝ) ^ (3 / 2 : ℝ) / (q v : ℝ) ^ x < 1 := fun v ↦ by
    have hqv : 1 < q v := one_lt_absNorm v
    have hq1 : (1 : ℝ) < (q v : ℝ) := by exact_mod_cast hqv
    rw [div_lt_one (rpow_pos_of_pos (by linarith) _)]
    exact rpow_lt_rpow_of_exponent_lt hq1 hx
  let C0 : ℝ := ∏ v ∈ S0, (1 - (q v : ℝ) ^ (3 / 2 : ℝ) / (q v : ℝ) ^ x)⁻¹
  have hC0_pos : 0 < C0 := prod_pos fun v _ ↦ inv_pos.mpr (by linarith [hsmall_lt1 v])
  let d : ℕ := Module.finrank ℤ (𝓞 K)
  have hsum1 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ (x - 1 / 2))⁻¹) :=
    summable_nat_rpow_inv.mpr (by linarith)
  have hsum2 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ (2 * (x - 1)))⁻¹) :=
    summable_nat_rpow_inv.mpr (by linarith)
  let C1 : ℝ := exp (64 * (d : ℝ) * ∑' m : ℕ, ((m : ℝ) ^ (x - 1 / 2))⁻¹)
  let C2 : ℝ := exp (4 * (d : ℝ) * ∑' m : ℕ, ((m : ℝ) ^ (2 * (x - 1)))⁻¹)
  let C : ℝ := C0 * C1 * C2
  have hfac_small : ∀ v, q v < Q0 → ∀ N,
      ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x ≤
        (1 - (q v : ℝ) ^ (3 / 2 : ℝ) / (q v : ℝ) ^ x)⁻¹ := fun v hv N ↦ by
    have hqv : 1 < q v := one_lt_absNorm v
    have hRv : R v = (q v : ℝ) ^ (3 / 2 : ℝ) := if_pos hv
    have := geom_factor_bound (q v) hqv (R v) x (hR_pos v).le (by rw [hRv]; exact hsmall_lt1 v) N
    simpa [M, hRv] using this
  have hfac_deg1 : ∀ v, Q0 ≤ q v → (q v).Prime → ∀ N,
      ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x ≤
        exp (64 * ((q v : ℝ) ^ (x - 1 / 2))⁻¹) := fun v hv hpr N ↦ by
    have hqv : 1 < q v := one_lt_absNorm v
    have hqpos : (0 : ℝ) < (q v : ℝ) := by positivity
    have hRv : R v = 32 * sqrt (q v) := by
      dsimp only [R]; rw [if_neg (Nat.not_lt.mpr hv), if_pos hpr]
    have hratio : R v / (q v : ℝ) ^ x = 32 * (q v : ℝ) ^ (1 / 2 - x) := by
      rw [hRv, sqrt_eq_rpow, mul_div_assoc, ← rpow_sub hqpos]
    have hr_le : R v / (q v : ℝ) ^ x ≤ 1 / 2 := by
      rw [hratio]; exact (hQ0 (q v) hv).2.1
    have h1 := geom_factor_bound (q v) hqv (R v) x (hR_pos v).le (by linarith) N
    have hinv_le : (1 - R v / (q v : ℝ) ^ x)⁻¹ ≤ 1 + 2 * (R v / (q v : ℝ) ^ x) := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith [div_nonneg (hR_pos v).le (rpow_nonneg hqpos.le x)]
    have hexp : 1 + 2 * (R v / (q v : ℝ) ^ x) ≤ exp (64 * ((q v : ℝ) ^ (x - 1 / 2))⁻¹) := by
      have heq : 2 * (R v / (q v : ℝ) ^ x) = 64 * ((q v : ℝ) ^ (x - 1 / 2))⁻¹ := by
        rw [hratio, ← rpow_neg hqpos.le, show -(x - 1 / 2) = 1 / 2 - x by ring]; ring
      rw [heq]; linarith [add_one_le_exp (64 * ((q v : ℝ) ^ (x - 1 / 2))⁻¹)]
    exact h1.trans (hinv_le.trans hexp)
  have hfac_deg2 : ∀ v, Q0 ≤ q v → ¬ (q v).Prime → ∀ N,
      ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x ≤
        exp (4 * ((absNorm (v.asIdeal.under ℤ) : ℝ) ^ (2 * (x - 1)))⁻¹) :=
    fun v hv hnp N ↦ by
    have hqv : 1 < q v := one_lt_absNorm v
    have hqpos : (0 : ℝ) < (q v : ℝ) := by positivity
    have hRv : R v = (q v : ℝ) + 1 := by
      dsimp only [R]; rw [if_neg (Nat.not_lt.mpr hv), if_neg hnp]
    have hratio_le : R v / (q v : ℝ) ^ x ≤ 2 * (q v : ℝ) ^ (1 - x) := by
      rw [hRv]
      have hq1 : (q v : ℝ) + 1 ≤ 2 * (q v : ℝ) := by
        have : (1 : ℝ) ≤ (q v : ℝ) := by exact_mod_cast (le_of_lt hqv)
        linarith
      calc ((q v : ℝ) + 1) / (q v : ℝ) ^ x
          ≤ (2 * (q v : ℝ)) / (q v : ℝ) ^ x :=
            div_le_div_of_nonneg_right hq1 (rpow_nonneg hqpos.le x)
        _ = 2 * ((q v : ℝ) ^ (1 : ℝ) / (q v : ℝ) ^ x) := by rw [rpow_one, mul_div_assoc]
        _ = 2 * (q v : ℝ) ^ (1 - x) := by rw [← rpow_sub hqpos]
    have hr_le : R v / (q v : ℝ) ^ x ≤ 1 / 2 := hratio_le.trans (hQ0 (q v) hv).2.2
    have h1 := geom_factor_bound (q v) hqv (R v) x (hR_pos v).le (by linarith) N
    have hinv_le : (1 - R v / (q v : ℝ) ^ x)⁻¹ ≤ 1 + 2 * (R v / (q v : ℝ) ^ x) := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith [div_nonneg (hR_pos v).le (rpow_nonneg hqpos.le x)]
    set pv := absNorm (v.asIdeal.under ℤ)
    have hpv_pos : (0 : ℝ) < (pv : ℝ) := cast_pos.mpr (absNorm_under_prime v).pos
    have hsq_le : (pv : ℝ) ^ 2 ≤ (q v : ℝ) := by
      exact_mod_cast sq_under_le_absNorm_of_not_prime v hnp
    have hpow_le : (q v : ℝ) ^ (1 - x) ≤ ((pv : ℝ) ^ (2 * (x - 1)))⁻¹ := by
      rw [show (1 - x : ℝ) = -(x - 1) by ring, rpow_neg hqpos.le,
        inv_le_inv₀ (rpow_pos_of_pos hqpos _) (rpow_pos_of_pos hpv_pos _)]
      calc (pv : ℝ) ^ (2 * (x - 1))
          = ((pv : ℝ) ^ (2 : ℝ)) ^ (x - 1) := by rw [rpow_mul hpv_pos.le]
        _ = ((pv : ℝ) ^ 2) ^ (x - 1) := by norm_cast
        _ ≤ (q v : ℝ) ^ (x - 1) :=
            rpow_le_rpow (by positivity) hsq_le (by linarith)
    have hexp : 1 + 2 * (R v / (q v : ℝ) ^ x) ≤
        exp (4 * ((pv : ℝ) ^ (2 * (x - 1)))⁻¹) := by
      have hle : 2 * (R v / (q v : ℝ) ^ x) ≤ 4 * ((pv : ℝ) ^ (2 * (x - 1)))⁻¹ := by
        linarith [hratio_le, hpow_le]
      have hexp_le := add_one_le_exp (4 * ((pv : ℝ) ^ (2 * (x - 1)))⁻¹)
      linarith
    exact h1.trans (hinv_le.trans hexp)
  -- Final LSeriesSummable proof via Icc 1 N
  rw [LSeriesSummable]
  refine Summable.of_norm_bounded (g := fun n ↦ ‖LSeries.term (fun k ↦ (E.LFunction k : ℂ)) x n‖) ?_
    fun _ ↦ le_rfl
  refine summable_of_sum_le (c := C) (fun _ ↦ norm_nonneg _) fun F ↦ ?_
  let N := F.sup id
  have hN_ev : ∀ᶠ S in atTop, ∀ n ∈ Icc 1 N, (∏ v ∈ S, ef v) n = E.LFunction n := by
    rw [hL_eq]
    exact (eventually_all_finset (Icc 1 N)).mpr fun n _ ↦ hconv n
  obtain ⟨S, hS⟩ := eventually_atTop.mp hN_ev
  have hS' := hS S le_rfl
  let A_sm := S.filter (fun v ↦ q v < Q0)
  let A_d1 := S.filter (fun v ↦ Q0 ≤ q v ∧ (q v).Prime)
  let A_d2 := S.filter (fun v ↦ Q0 ≤ q v ∧ ¬ (q v).Prime)
  have hpart_S : ∏ v ∈ S, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x =
      (∏ v ∈ A_sm, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x) *
      (∏ v ∈ A_d1, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x) *
      (∏ v ∈ A_d2, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x) := by
    have h1 := (prod_filter_mul_prod_filter_not S (fun v ↦ q v < Q0)
      (fun v ↦ ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x)).symm
    have h2 := (prod_filter_mul_prod_filter_not (S.filter (fun v ↦ ¬ q v < Q0))
      (fun v ↦ (q v).Prime) (fun v ↦ ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x)).symm
    have hA1 : (S.filter (fun v ↦ ¬ q v < Q0)).filter (fun v ↦ (q v).Prime) = A_d1 := by
      ext v; simp [A_d1, and_assoc]
    have hA2 : (S.filter (fun v ↦ ¬ q v < Q0)).filter (fun v ↦ ¬ (q v).Prime) = A_d2 := by
      ext v; simp [A_d2, and_assoc]
    rw [h1, h2, hA1, hA2, mul_assoc]
  have hnn : ∀ v, 0 ≤ ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x := fun v ↦
    sum_nonneg fun n _ ↦ div_nonneg (hM_nonneg v n) (rpow_nonneg (cast_nonneg _) _)
  have hB0 : ∏ v ∈ A_sm, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x ≤ C0 := by
    have hsub : A_sm ⊆ S0 := fun v hv ↦ hS0_mem v (mem_filter.mp hv).2
    let g0 : Place K → ℝ := fun v ↦ (1 - (q v : ℝ) ^ (3 / 2 : ℝ) / (q v : ℝ) ^ x)⁻¹
    have hg0_ge1 : ∀ v, 1 ≤ g0 v := fun v ↦ by
      dsimp only [g0]
      rw [one_le_inv₀ (by linarith [hsmall_lt1 v])]
      have : 0 ≤ (q v : ℝ) ^ (3 / 2 : ℝ) / (q v : ℝ) ^ x := by positivity
      linarith
    have h1_le_diff : 1 ≤ ∏ v ∈ S0 \ A_sm, g0 v := by
      induction (S0 \ A_sm) using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [prod_insert ha]
        have := hg0_ge1 a
        nlinarith
    calc ∏ v ∈ A_sm, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x
        ≤ ∏ v ∈ A_sm, g0 v :=
          prod_le_prod (fun v _ ↦ hnn v) fun v hv ↦
            hfac_small v (mem_filter.mp hv).2 N
      _ = 1 * ∏ v ∈ A_sm, g0 v := (one_mul _).symm
      _ ≤ (∏ v ∈ S0 \ A_sm, g0 v) * ∏ v ∈ A_sm, g0 v :=
          mul_le_mul_of_nonneg_right h1_le_diff
            (prod_nonneg fun v _ ↦ le_trans zero_le_one (hg0_ge1 v))
      _ = C0 := prod_sdiff hsub
  have hexp_fib : ∀ (T : Finset (Place K)) (u : Place K → ℕ)
      (c e : ℝ), 0 ≤ c → Summable (fun m : ℕ ↦ ((m : ℝ) ^ e)⁻¹) →
      (∀ v ∈ T, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x ≤ exp (c * ((u v : ℝ) ^ e)⁻¹)) →
      (∀ m ∈ T.image u, (T.filter (fun v ↦ u v = m)).card ≤ d) →
      ∏ v ∈ T, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x ≤
        exp (c * (d : ℝ) * ∑' m : ℕ, ((m : ℝ) ^ e)⁻¹) := fun T u c e hc hsm hfac hcard ↦ by
    calc ∏ v ∈ T, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x
        ≤ ∏ v ∈ T, exp (c * ((u v : ℝ) ^ e)⁻¹) := prod_le_prod (fun v _ ↦ hnn v) hfac
      _ = exp (∑ v ∈ T, c * ((u v : ℝ) ^ e)⁻¹) := (exp_sum _ _).symm
      _ ≤ exp (c * (d : ℝ) * ∑' m : ℕ, ((m : ℝ) ^ e)⁻¹) := by
          rw [← mul_sum, mul_assoc]
          refine exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hc)
          have hgrp : ∑ v ∈ T, ((u v : ℝ) ^ e)⁻¹ =
              ∑ m ∈ T.image u, ((T.filter (fun v ↦ u v = m)).card : ℝ) * ((m : ℝ) ^ e)⁻¹ := by
            rw [← sum_fiberwise_of_maps_to (g := u) (t := T.image u) (fun v hv ↦ mem_image_of_mem u hv)]
            exact sum_congr rfl fun m _ ↦ by
              rw [sum_congr rfl (fun v hv ↦ by rw [(mem_filter.mp hv).2]), sum_const, nsmul_eq_mul]
          rw [hgrp]
          calc ∑ m ∈ T.image u, ((T.filter (fun v ↦ u v = m)).card : ℝ) * ((m : ℝ) ^ e)⁻¹
              ≤ ∑ m ∈ T.image u, (d : ℝ) * ((m : ℝ) ^ e)⁻¹ :=
                sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hcard m hm) (by positivity)
            _ = (d : ℝ) * ∑ m ∈ T.image u, ((m : ℝ) ^ e)⁻¹ := by rw [mul_sum]
            _ ≤ (d : ℝ) * ∑' m : ℕ, ((m : ℝ) ^ e)⁻¹ :=
                mul_le_mul_of_nonneg_left (hsm.sum_le_tsum _ fun _ _ ↦ by positivity) (cast_nonneg _)
  have hB1 : ∏ v ∈ A_d1, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x ≤ C1 :=
    hexp_fib A_d1 q 64 (x - 1 / 2) (by norm_num) hsum1
      (fun v hv ↦ hfac_deg1 v (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2 N)
      fun m hm ↦ by
        obtain ⟨v0, hv0, rfl⟩ := mem_image.mp hm
        exact card_heightOneSpectrum_absNorm_eq_le K (q v0) (mem_filter.mp hv0).2.2 _
          fun v hv ↦ (mem_filter.mp hv).2
  have hB2 : ∏ v ∈ A_d2, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x ≤ C2 :=
    hexp_fib A_d2 (fun v ↦ absNorm (v.asIdeal.under ℤ)) 4 (2 * (x - 1)) (by norm_num) hsum2
      (fun v hv ↦ hfac_deg2 v (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2 N)
      fun m hm ↦ by
        obtain ⟨v0, _, rfl⟩ := mem_image.mp hm
        exact card_heightOneSpectrum_under_eq_le K _ (absNorm_under_prime v0) _
          fun v hv ↦ (mem_filter.mp hv).2
  calc ∑ n ∈ F, ‖LSeries.term (fun k ↦ (E.LFunction k : ℂ)) x n‖
      = ∑ n ∈ F.filter (· ≠ 0), |(E.LFunction n : ℝ)| / (n : ℝ) ^ x := by
        rw [sum_filter]
        refine sum_congr rfl fun n _ ↦ ?_
        split_ifs with hn
        · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_intCast,
            Complex.norm_natCast_cpow_of_pos (pos_of_ne_zero hn), Complex.ofReal_re]
        · push Not at hn; simp [hn]
    _ ≤ ∑ n ∈ Icc 1 N, |(E.LFunction n : ℝ)| / (n : ℝ) ^ x := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦
          div_nonneg (abs_nonneg _) (rpow_nonneg (cast_nonneg _) _)
        intro n hn
        rw [mem_filter] at hn
        exact mem_Icc.mpr ⟨pos_of_ne_zero hn.2, le_sup (f := id) hn.1⟩
    _ ≤ ∑ n ∈ Icc 1 N, (∏ v ∈ S, M v) n / (n : ℝ) ^ x := by
        refine sum_le_sum fun n hn ↦ div_le_div_of_nonneg_right ?_
          (rpow_nonneg (cast_nonneg _) _)
        rw [← hS' n hn]
        exact finset_prod_abs_le S ef M hM_bound n
    _ ≤ ∏ v ∈ S, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x :=
        finset_sum_prod_le S M hM_nonneg N x
    _ = (∏ v ∈ A_sm, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x) *
        (∏ v ∈ A_d1, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x) *
        (∏ v ∈ A_d2, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x) := hpart_S
    _ ≤ C0 * C1 * C2 := by
        have h0 : 0 ≤ ∏ v ∈ A_sm, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x :=
          prod_nonneg fun v _ ↦ hnn v
        have h1 : 0 ≤ ∏ v ∈ A_d1, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x :=
          prod_nonneg fun v _ ↦ hnn v
        have h2 : 0 ≤ ∏ v ∈ A_d2, ∑ n ∈ Icc 1 N, M v n / (n : ℝ) ^ x :=
          prod_nonneg fun v _ ↦ hnn v
        exact mul_le_mul (mul_le_mul hB0 hB1 h1 hC0_pos.le) hB2 h2
          (mul_nonneg hC0_pos.le (Real.exp_pos _).le)

end EulerProductSummable

end HassePart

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

theorem theta_mellin
    (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun c x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * x) : ℂ)
    ∀ c : ℝ, 0 < c → LocallyIntegrableOn (θ c) (Ioi 0) ∧
      (∀ r : ℝ, θ c =O[atTop] (fun x : ℝ ↦ x ^ r)) ∧
      ∀ s : ℂ, 3 / 2 < s.re → HasMellin (θ c) s
        ((c : ℂ) ^ (-s) * Complex.Gamma s ^ d * E.LSeries s) := by
  intro d W θ c hc
  have hL : ∀ σ : ℝ, 3 / 2 < σ → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) σ :=
    fun σ hσ ↦ lseries_summable K E σ hσ
  have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel Module.finrank_pos
  have hW_eq : W = WFun (d - 1) := rfl
  have hL_norm : ∀ σ : ℝ, 3 / 2 < σ →
      Summable (fun n : ℕ ↦ ‖(E.LFunction n : ℂ)‖ * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ))) :=
    fun σ hσ ↦ (hL σ hσ).norm.congr fun n ↦ by
      by_cases hn : n = 0
      · simp [LSeries.term, hn]
      · simp only [LSeries.term, hn, ↓reduceIte, rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
        rw [norm_mul, norm_inv, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          ofReal_re]
  have hθ_bound : ∀ σ : ℝ, 3 / 2 < σ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖θ c x‖ ≤ C * x ^ (-σ) := fun σ hσ ↦ by
    have hσ0 : 0 < σ := by linarith
    let A : ℝ := σ * Gamma σ ^ d * c ^ (-σ)
    have hA0 : 0 ≤ A := by have := Gamma_pos_of_pos hσ0; positivity
    let S : ℝ := ∑' n : ℕ, ‖(E.LFunction n : ℂ)‖ * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ))
    refine ⟨A * S, mul_nonneg hA0 (tsum_nonneg fun n ↦ by split_ifs <;> positivity), fun x hx ↦ ?_⟩
    have hterm : ∀ n : ℕ, ‖(E.LFunction n : ℂ) * (W (c * n * x) : ℂ)‖ ≤
        A * x ^ (-σ) * (‖(E.LFunction n : ℂ)‖ * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ))) := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        rw [hW_eq, norm_mul, norm_real, norm_of_nonneg (WFun_nonneg (d - 1) _)]
        have hWle := WFun_le_mellin (d - 1) σ hσ0 (c * n * x) (mul_pos (mul_pos hc hn_pos) hx)
        rw [hd_eq, mul_rpow (mul_pos hc hn_pos).le hx.le, mul_rpow hc.le hn_pos.le] at hWle
        simp only [hn, ↓reduceIte]
        exact (mul_le_mul_of_nonneg_left hWle (norm_nonneg _)).trans_eq (by dsimp only [A]; ring)
    have hmaj := (hL_norm σ hσ).mul_left (A * x ^ (-σ))
    have hsum := hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    calc ‖θ c x‖ ≤ ∑' n : ℕ, ‖(E.LFunction n : ℂ) * (W (c * n * x) : ℂ)‖ :=
          norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' n : ℕ, A * x ^ (-σ) *
            (‖(E.LFunction n : ℂ)‖ * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ))) :=
          Summable.tsum_le_tsum hterm hsum hmaj
      _ = A * S * x ^ (-σ) := by rw [tsum_mul_left]; ring
  have hθ_meas : AEStronglyMeasurable (θ c) (volume.restrict (Ioi 0)) := by
    have hm : Measurable fun x : ℝ ↦ ∑' n : ℕ,
        (E.LFunction n : ℂ) * ((WEnn (d - 1) (c * n * x)).toReal : ℂ) :=
      Measurable.tsum fun _ ↦ measurable_const.mul (continuous_ofReal.measurable.comp
        (measurable_toReal.comp ((WEnn_meas (d - 1)).comp (measurable_const.mul measurable_id))))
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp only [θ]; congr 1; ext n
    by_cases hn : n = 0
    · subst hn; simp
    · rw [hW_eq, WFun_toReal (d - 1) _
        (mul_pos (mul_pos hc (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) hx)]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, hC0, hC⟩ := hθ_bound 2 (by norm_num)
    intro x hx
    have hx0 : 0 < x := hx
    refine ⟨Ioo (x / 2) (2 * x), mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
    refine Integrable.mono' (g := fun _ : ℝ ↦ C * (x / 2) ^ (-(2 : ℝ)))
      (integrableOn_const (by simp))
      (hθ_meas.mono_measure (Measure.restrict_mono (fun t ht ↦ by show 0 < t; linarith [ht.1]) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hC t (by linarith [ht.1])).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith) ht.1.le (by norm_num)) hC0)
  · intro r
    obtain ⟨C, hC0, hC⟩ := hθ_bound (max 2 (-r)) (lt_of_lt_of_le (by norm_num) (le_max_left 2 (-r)))
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    rw [norm_of_nonneg (rpow_nonneg hx0.le r)]
    exact (hC x hx0).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by have := le_max_right 2 (-r); linarith)) hC0)
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    let F : ℕ → ℝ → ℂ := fun n x ↦ (x : ℂ) ^ (s - 1) • ((E.LFunction n : ℂ) * (W (c * n * x) : ℂ))
    have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi 0) := fun n ↦ by
      by_cases hn : n = 0
      · subst hn; exact integrableOn_zero.congr_fun (fun _ _ ↦ by simp [F]) measurableSet_Ioi
      · have hcn : 0 < c * (n : ℝ) := mul_pos hc (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        refine ((WFun_scale_int (m := d - 1) hcn hs0).smul (E.LFunction n : ℂ)).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        simp only [F, hW_eq, Pi.smul_apply, smul_eq_mul]; ring
    have hF_norm_eq : ∀ n : ℕ, ∫ x in Ioi 0, ‖F n x‖ =
        (c ^ (-s.re) * Gamma s.re ^ d) *
          (‖(E.LFunction n : ℂ)‖ * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re))) := fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp [F]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hcn : 0 < c * (n : ℝ) := mul_pos hc hn_pos
        have henn : ∫⁻ x in Ioi 0, ofReal ‖F n x‖ =
            ofReal (‖(E.LFunction n : ℂ)‖ * ((c * (n : ℝ)) ^ (-s.re) * Gamma s.re ^ d)) := by
          have hcongr : ∫⁻ x in Ioi 0, ofReal ‖F n x‖ = ofReal ‖(E.LFunction n : ℂ)‖ *
                ∫⁻ x in Ioi 0, ofReal (x ^ (s.re - 1)) * WEnn (d - 1) (c * n * x) := by
            rw [← lintegral_const_mul' _ _ ofReal_ne_top]
            refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
            simp only [F, hW_eq, smul_eq_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx,
              sub_re, one_re, norm_real,
              norm_of_nonneg (WFun_nonneg (d - 1) _)]
            rw [ofReal_mul (rpow_nonneg hx.le _), ofReal_mul (norm_nonneg _),
              ofReal_WFun (d - 1) _ (mul_pos hcn hx), mul_left_comm]
          rw [hcongr, lintegral_mellin_scale hcn (WEnn (d - 1)),
            WEnn_lintegral_mellin (d - 1) s.re hs0, hd_eq,
            ← ofReal_mul (rpow_nonneg hcn.le _), ← ofReal_mul (norm_nonneg _)]
        have hof := ofReal_integral_eq_lintegral_ofReal (hF_int n).norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
        rw [henn] at hof
        have hval := (ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (mul_nonneg (rpow_nonneg hcn.le _)
            (pow_nonneg (Gamma_pos_of_pos hs0).le _)))).mp hof
        rw [hval, mul_rpow hc.le hn_pos.le]
        simp only [hn, ↓reduceIte]; ring
    have hF_norm_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi 0, ‖F n x‖) := by
      simp_rw [hF_norm_eq]; exact (hL_norm s.re hs).mul_left _
    have htsum_eq : ∀ x : ℝ, ∑' n : ℕ, F n x = (x : ℂ) ^ (s - 1) • θ c x := fun x ↦ by
      simp only [F, θ, smul_eq_mul, tsum_mul_left]
    have hconv_θ : MellinConvergent (θ c) s := by
      refine ⟨(continuous_ofReal.measurable.pow_const _).aestronglyMeasurable.smul hθ_meas, ?_⟩
      rw [HasFiniteIntegral]
      have hle : ∫⁻ (x : ℝ) in Ioi 0, ‖(x : ℂ) ^ (s - 1) • θ c x‖ₑ ≤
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
        (c : ℂ) ^ (-s) * Complex.Gamma s ^ d *
          LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s n := fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp [F, LSeries.term]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have h1 : ∫ x in Ioi 0, F n x = (E.LFunction n : ℂ) *
            mellin (fun x : ℝ ↦ (W (c * n * x) : ℂ)) s := by
          unfold mellin; rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp only [F, smul_eq_mul]; ring
        rw [h1, hW_eq, mellin_comp_mul_left (fun x : ℝ ↦ (WFun (d - 1) x : ℂ)) s (mul_pos hc hn_pos),
          (WFun_hasMellin (d - 1) s hs0).2, hd_eq, smul_eq_mul,
          Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le hn_pos.le,
          ofReal_natCast]
        simp_rw [cpow_neg]
        simp only [LSeries.term, hn, ↓reduceIte, div_eq_mul_inv]; ring
    simp_rw [hterm_int, tsum_mul_left]; rfl

end ThetaMellin


end MellinSection

end OMA_NFHasse

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2.H1 := by
  intro K _ _ _ E _
  simpa only [one_mul, Complex.ofReal_one, Complex.one_cpow] using
    OMA_NFHasse.theta_mellin K E 1 zero_lt_one
