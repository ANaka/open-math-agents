import OMAReductions.R_RiemannHypothesis_li_criterion_R1
import Mathlib

/-!
Compact proof of Li's criterion for the Riemann Hypothesis (`RiemannHypothesis.li_criterion`
and its forward direction `li_criterion_mp`).
-/

namespace OMA_Li

open Complex Real Set Filter Topology MeasureTheory Metric Finset
open scoped ComplexConjugate

abbrev NPZ := RiemannHypothesis.nontrivialPosZeros

/- Section 1: Analytic continuation of Euler-Maclaurin on `{Re s > 0} \ {1}` -/

noncomputable def zTerm (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), ((x - (n + 1 : ℝ) : ℂ) / (x : ℂ) ^ (s + 1))

lemma zTerm_ofReal (n : ℕ) (x : ℝ) : zTerm n x = (ZetaAsymptotics.term (n + 1) x : ℂ) := by
  simp only [zTerm, ZetaAsymptotics.term, ← intervalIntegral.integral_ofReal]
  rw [show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
    show (n + 2 : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le (by linarith : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1)] at ht
  push_cast; rw [ofReal_cpow (le_trans (by positivity) ht.1)]; push_cast; rfl

lemma norm_zTerm_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖zTerm n s‖ ≤ 1 / (n + 1 : ℝ) ^ (s.re + 1) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : ℝ ↦ (x - (n + 1 : ℝ) : ℂ) / (x : ℂ) ^ (s + 1))
    (a := (n + 1 : ℝ)) (b := n + 2) (C := 1 / (n + 1 : ℝ) ^ (s.re + 1)) fun x hx ↦ by
      rw [uIoc_of_le (by linarith)] at hx
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1.le
      rw [norm_div, norm_cpow_eq_rpow_re_of_pos hx0, add_re, one_re,
        show (x - (n + 1 : ℝ) : ℂ) = ((x - (n + 1 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        norm_real, norm_of_nonneg (by linarith [hx.1])]
      exact div_le_div₀ zero_le_one (by linarith [hx.2]) (by positivity) (rpow_le_rpow (by positivity) hx.1.le (by linarith))
  exact h.trans_eq (by rw [show (n + 2 : ℝ) - (n + 1 : ℝ) = 1 by ring, abs_one, mul_one])

lemma differentiableOn_zTerm (n : ℕ) : DifferentiableOn ℂ (zTerm n) {s | 0 < s.re} := by
  intro s₀ hs₀
  let δ := s₀.re / 2
  have hδ : 0 < δ := half_pos hs₀
  have hle : (n + 1 : ℝ) ≤ n + 2 := by linarith
  have hcont (s : ℂ) : ContinuousOn (fun x : ℝ ↦ (x - (n + 1 : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)) (Icc (n + 1) (n + 2)) := fun x hx ↦ by
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    refine ContinuousAt.continuousWithinAt <| ContinuousAt.div (by fun_prop)
      ((continuousAt_ofReal_cpow_const _ _ (Or.inr hx0.ne')).comp continuousAt_id)
      (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hx0.ne')))
  have hcont' (s : ℂ) : ContinuousOn (fun x : ℝ ↦ -((x - (n + 1 : ℝ) : ℂ) * (Real.log x : ℂ)) / (x : ℂ) ^ (s + 1)) (Icc (n + 1) (n + 2)) := fun x hx ↦ by
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    refine ContinuousAt.continuousWithinAt <| ContinuousAt.div
      (ContinuousAt.neg (ContinuousAt.mul (by fun_prop) (continuous_ofReal.continuousAt.comp (continuousAt_log hx0.ne'))))
      ((continuousAt_ofReal_cpow_const _ _ (Or.inr hx0.ne')).comp continuousAt_id)
      (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hx0.ne')))
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s (x : ℝ) ↦ (x - (n + 1 : ℝ) : ℂ) / (x : ℂ) ^ (s + 1))
    (F' := fun s (x : ℝ) ↦ -((x - (n + 1 : ℝ) : ℂ) * (Real.log x : ℂ)) / (x : ℂ) ^ (s + 1))
    (bound := fun _ ↦ Real.log (n + 2) / (n + 1 : ℝ) ^ (δ + 1))
    (ball_mem_nhds s₀ hδ)
    (Eventually.of_forall fun s ↦ ((hcont s).mono (by rw [uIoc_of_le hle]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
    ((hcont s₀).intervalIntegrable_of_Icc hle)
    (((hcont' s₀).mono (by rw [uIoc_of_le hle]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
    (ae_of_all _ fun x hx s hs ↦ by
      rw [uIoc_of_le hle] at hx
      have hx1 : (1 : ℝ) ≤ x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      have hx0 : 0 < x := by linarith
      have hre : δ < s.re := by
        have h1 : |s.re - s₀.re| < δ := by simpa [sub_re] using (abs_re_le_norm (s - s₀)).trans_lt (mem_ball_iff_norm.mp hs)
        dsimp [δ] at h1 ⊢; linarith [(abs_lt.mp h1).1]
      rw [norm_div, norm_neg, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, add_re, one_re,
        show (x - (n + 1 : ℝ) : ℂ) = ((x - (n + 1 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        norm_real, norm_of_nonneg (by linarith [hx.1]), norm_real, norm_of_nonneg (log_nonneg hx1)]
      exact div_le_div₀ (log_nonneg (by linarith))
        ((mul_le_mul (by linarith [hx.2]) (log_le_log hx0 hx.2) (log_nonneg hx1) zero_le_one).trans_eq (one_mul _))
        (by positivity) ((rpow_le_rpow (by positivity) hx.1.le (by linarith)).trans'
          (rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith))))
    (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun x hx s _ ↦ by
      rw [uIoc_of_le hle] at hx
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1.le
      have h1 : HasDerivAt (fun w : ℂ ↦ (x : ℂ) ^ (-(w + 1))) ((x : ℂ) ^ (-(s + 1)) * Complex.log x * (-1)) s :=
        ((hasDerivAt_id s).add_const 1).neg.const_cpow (Or.inl (ofReal_ne_zero.mpr hx0.ne'))
      exact (h1.const_mul (x - (n + 1 : ℝ) : ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by dsimp only; rw [cpow_neg, div_eq_mul_inv])
        |>.congr_deriv (by rw [cpow_neg, ← ofReal_log hx0.le]; ring))
  exact hderiv.2.differentiableAt.differentiableWithinAt

lemma riemannZeta_eq_em {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) - s * ∑' n : ℕ, zTerm n s := by
  let U : Set ℂ := {z | 0 < z.re} \ {1}
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  have hsum_diff : DifferentiableOn ℂ (fun z ↦ ∑' n : ℕ, zTerm n z) {z | 0 < z.re} := fun z hz ↦ by
    let δ := z.re / 2; have hδ : 0 < δ := half_pos hz
    have hV : IsOpen {w : ℂ | δ < w.re} := isOpen_lt continuous_const continuous_re
    have hD : DifferentiableOn ℂ (fun w ↦ ∑' n : ℕ, zTerm n w) {w | δ < w.re} :=
      differentiableOn_tsum_of_summable_norm (u := fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ (δ + 1))
        (by exact_mod_cast (summable_nat_add_iff 1).mpr (summable_one_div_nat_rpow.mpr (by linarith)))
        (fun n ↦ (differentiableOn_zTerm n).mono fun _ hw ↦ hδ.trans hw) hV fun n w hw ↦
          (norm_zTerm_le n (hδ.trans hw)).trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
            (rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith [show δ < w.re from hw])))
    exact (hD.differentiableAt (hV.mem_nhds (by change δ < z.re; dsimp [δ]; linarith [show 0 < z.re from hz]))).differentiableWithinAt
  have hZ_an : AnalyticOnNhd ℂ (fun z ↦ z / (z - 1) - z * ∑' n : ℕ, zTerm n z) U :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦
      (((differentiableAt_id (x := z)).div ((differentiableAt_id (x := z)).sub_const 1) (sub_ne_zero.mpr hz.2)).sub
        ((differentiableAt_id (x := z)).mul (hsum_diff.differentiableAt
          ((isOpen_lt continuous_const continuous_re).mem_nhds hz.1)))).differentiableWithinAt) hUo
  have hU_conn : IsPreconnected U := by
    let A := reCLM ⁻¹' Ioo 0 1; let B := reCLM ⁻¹' Ioi 1
    let C := reCLM ⁻¹' Ioi 0 ∩ imCLM ⁻¹' Ioi 0; let D := reCLM ⁻¹' Ioi 0 ∩ imCLM ⁻¹' Iio 0
    have hA : IsPreconnected A := ((convex_Ioo 0 1).linear_preimage reCLM.toLinearMap).isPreconnected
    have hB : IsPreconnected B := ((convex_Ioi 1).linear_preimage reCLM.toLinearMap).isPreconnected
    have hC : IsPreconnected C := (((convex_Ioi 0).linear_preimage reCLM.toLinearMap).inter ((convex_Ioi 0).linear_preimage imCLM.toLinearMap)).isPreconnected
    have hD : IsPreconnected D := (((convex_Ioi 0).linear_preimage reCLM.toLinearMap).inter ((convex_Iio 0).linear_preimage imCLM.toLinearMap)).isPreconnected
    have hUeq : U = ((A ∪ C) ∪ B) ∪ D := by
      ext z; simp [U, A, B, C, D]
      refine ⟨fun ⟨hr, h1⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases lt_trichotomy z.re 1 with h | h | h
        · exact Or.inl (Or.inl (Or.inl ⟨hr, h⟩))
        · rcases lt_or_gt_of_ne (fun hi ↦ h1 (Complex.ext (by simp [h]) (by simpa using hi))) with hi | hi
          · exact Or.inr ⟨hr, hi⟩
          · exact Or.inl (Or.inl (Or.inr ⟨hr, hi⟩))
        · exact Or.inl (Or.inr h)
      · rcases h with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | h1) | ⟨h1, h2⟩
        · exact ⟨h1, fun h ↦ by rw [h, one_re] at h2; linarith⟩
        · exact ⟨h1, fun h ↦ by rw [h, one_im] at h2; linarith⟩
        · exact ⟨by linarith, fun h ↦ by rw [h, one_re] at h1; linarith⟩
        · exact ⟨h1, fun h ↦ by rw [h, one_im] at h2; linarith⟩
    rw [hUeq]
    exact ((hA.union (1 / 2 + I) (by simp [A]; norm_num) (by simp [C]) hC).union (2 + I)
      (Or.inr (by simp [C])) (by simp [B]) hB).union (2 - I) (Or.inr (by simp [B])) (by simp [D]) hD
  have hreal (x : ℝ) (hx : 1 < x) : riemannZeta x = (x : ℂ) / ((x : ℂ) - 1) - (x : ℂ) * ∑' n : ℕ, zTerm n x := by
    have hsum : ∑' n : ℕ, (1 / (n + 1 : ℂ) ^ (x : ℂ)) = ((∑' n : ℕ, 1 / (n + 1 : ℝ) ^ x : ℝ) : ℂ) := by
      rw [ofReal_tsum]; congr 1 with n; rw [ofReal_div, ofReal_one, ofReal_cpow (by positivity)]; push_cast; rfl
    have h1 := ZetaAsymptotics.zeta_limit_aux1 hx
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp [hx]), hsum, show ∑' n : ℕ, zTerm n x = (ZetaAsymptotics.termTSum x : ℂ) by
      simp only [zTerm_ofReal, ZetaAsymptotics.termTSum, ofReal_tsum]]
    have h2 : (∑' n : ℕ, 1 / (n + 1 : ℝ) ^ x) = x / (x - 1) - x * ZetaAsymptotics.termTSum x := by
      have : x / (x - 1) = 1 / (x - 1) + 1 := by field_simp [sub_ne_zero.mpr hx.ne']; ring
      linarith
    rw [h2]; push_cast; rfl
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), riemannZeta z = z / (z - 1) - z * ∑' n : ℕ, zTerm n z := by
    rw [frequently_iff]; intro V hV
    obtain ⟨W, hWo, h2W, hWV⟩ := mem_nhdsWithin.mp hV
    obtain ⟨r, hr, hball⟩ := isOpen_iff.mp hWo 2 h2W
    let δ := min (r / 2) 1; have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
    refine ⟨((2 + δ : ℝ) : ℂ), hWV ⟨hball ?_, fun h ↦ by have := congrArg re h; simp at this; linarith⟩, hreal (2 + δ) (by linarith)⟩
    rw [mem_ball, dist_eq_norm, show ((2 + δ : ℝ) : ℂ) - 2 = (δ : ℂ) by push_cast; ring, norm_real, norm_of_nonneg hδ.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  exact (analyticOn_riemannZeta.mono fun _ hz ↦ hz.2).eqOn_of_preconnected_of_frequently_eq hZ_an hU_conn
    ⟨by norm_num, by norm_num⟩ hfreq ⟨hs, hs1⟩

lemma riemannZeta_ne_zero_of_Ioo {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : riemannZeta x ≠ 0 := by
  have heq := riemannZeta_eq_em (s := (x : ℂ)) (by simp [h0]) (fun h ↦ by have := congrArg re h; simp at this; linarith)
  have hre : (riemannZeta x).re = x / (x - 1) - x * ∑' n : ℕ, ZetaAsymptotics.term (n + 1) x := by
    rw [heq]; simp only [zTerm_ofReal, ← ofReal_tsum]; norm_cast
  have hnn : 0 ≤ ∑' n : ℕ, ZetaAsymptotics.term (n + 1) x := tsum_nonneg fun n ↦ ZetaAsymptotics.term_nonneg (n + 1) x
  have hneg : (riemannZeta x).re < 0 := by nlinarith [div_neg_of_pos_of_neg h0 (by linarith : x - 1 < 0)]
  intro h; rw [h, zero_re] at hneg; linarith

noncomputable def emConst : ℝ := 5 + ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ (6 / 5 : ℝ)

lemma emConst_pos : 0 < emConst :=
  add_pos_of_pos_of_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity)

lemma norm_riemannZeta_le_of_re_ge {s : ℂ} (hre : (1 / 5 : ℝ) ≤ s.re) (h1 : (1 / 5 : ℝ) ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ emConst * ‖s‖ := by
  have hs0 : 0 < s.re := lt_of_lt_of_le (by norm_num) hre
  rw [riemannZeta_eq_em hs0 (fun h ↦ by rw [h, sub_self, norm_zero] at h1; linarith)]
  have hsum : Summable fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ (6 / 5 : ℝ) := by
    exact_mod_cast (summable_nat_add_iff 1).mpr (summable_one_div_nat_rpow.mpr (by norm_num))
  have htl (n : ℕ) : ‖zTerm n s‖ ≤ 1 / (n + 1 : ℝ) ^ (6 / 5 : ℝ) :=
    (norm_zTerm_le n hs0).trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith : (6 / 5 : ℝ) ≤ s.re + 1)))
  have hnsum : Summable fun n : ℕ ↦ ‖zTerm n s‖ := hsum.of_norm_bounded fun n ↦ by rw [norm_of_nonneg (norm_nonneg _)]; exact htl n
  have htb := (norm_tsum_le_tsum_norm hnsum).trans (Summable.tsum_le_tsum htl hnsum hsum)
  calc ‖s / (s - 1) - s * ∑' n : ℕ, zTerm n s‖
      ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ * ‖∑' n : ℕ, zTerm n s‖ := (norm_sub_le _ _).trans_eq (by rw [norm_div, norm_mul])
    _ ≤ 5 * ‖s‖ + ‖s‖ * ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ (6 / 5 : ℝ) :=
        add_le_add ((div_le_iff₀ (by linarith)).mpr (by nlinarith [norm_nonneg s])) (mul_le_mul_of_nonneg_left htb (norm_nonneg s))
    _ = emConst * ‖s‖ := by dsimp [emConst]; ring

lemma norm_riemannZeta_two_add_im_ge (T : ℝ) : (1 / 4 : ℝ) ≤ ‖riemannZeta (2 + T * I)‖ := by
  let s : ℂ := 2 + T * I
  have hs : 1 < s.re := by simp [s]
  have hsum : Summable fun n : ℕ ↦ 1 / (n + 1 : ℂ) ^ s := by
    exact_mod_cast (summable_nat_add_iff 1).mpr (summable_one_div_nat_cpow.mpr hs)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hsum.tsum_eq_zero_add]
  have h2 : Summable fun n : ℕ ↦ 1 / (n + 2 : ℝ) ^ 2 := by
    exact_mod_cast (summable_nat_add_iff 2).mpr (summable_one_div_nat_pow.mpr one_lt_two)
  have hnb (n : ℕ) : ‖1 / ((n + 1 : ℕ) + 1 : ℂ) ^ s‖ = 1 / (n + 2 : ℝ) ^ 2 := by
    rw [norm_div, norm_one, show ((n + 1 : ℕ) + 1 : ℂ) = ((n + 2 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp [s]
  have hz2 : ∑' n : ℕ, 1 / (n + 2 : ℝ) ^ 2 = π ^ 2 / 6 - 1 := by
    have h0 := hasSum_zeta_two.tsum_eq
    have hs0 := hasSum_zeta_two.summable
    have hs1 : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := (summable_nat_add_iff 1).mpr hs0
    rw [hs0.tsum_eq_zero_add, hs1.tsum_eq_zero_add] at h0
    have heq : ∑' n : ℕ, 1 / (((n + 1 : ℕ) + 1 : ℕ) : ℝ) ^ 2 = ∑' n : ℕ, 1 / (n + 2 : ℝ) ^ 2 := by
      congr 1 with n; push_cast; ring
    rw [heq, show (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 by norm_num, show (1 : ℝ) / (((0 + 1 : ℕ) : ℝ) ^ 2) = 1 by norm_num] at h0
    linarith
  have htail : ‖∑' n : ℕ, 1 / ((n + 1 : ℕ) + 1 : ℂ) ^ s‖ ≤ 3 / 4 := by
    have hle := (norm_tsum_le_tsum_norm (h2.congr fun n ↦ (hnb n).symm)).trans_eq (by simp_rw [hnb]; exact hz2)
    nlinarith [pi_pos, pi_lt_d2]
  have hsub := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, 1 / ((n + 1 : ℕ) + 1 : ℂ) ^ s))
  rw [sub_neg_eq_add, norm_one, norm_neg] at hsub
  rw [show (1 : ℂ) / ((0 : ℕ) + 1 : ℂ) ^ s = 1 by simp]; linarith

/- Section 2: Zero symmetry, Jensen's inequality, and `Summable (1 / ‖ρ‖²)` -/

lemma one_sub_conj_mem_NPZ {ρ : ℂ} (hρ : ρ ∈ NPZ) : 1 - conj ρ ∈ NPZ := by
  obtain ⟨h0, h1, him, hz⟩ := hρ
  refine ⟨by simp [h1], by simp [h0], by simp [him], ?_⟩
  have hρ0 : ρ ≠ 0 := fun h ↦ by rw [h, zero_re] at h0; exact lt_irrefl 0 h0
  have h1ρ0 : 1 - ρ ≠ 0 := fun h ↦ by have := congrArg re h; simp at this; linarith
  have hΛ : completedRiemannZeta ρ = 0 := by
    rw [riemannZeta_def_of_ne_zero hρ0, div_eq_zero_iff] at hz
    exact hz.resolve_right (Gammaℝ_ne_zero_of_re_pos h0)
  have hζ1 : riemannZeta (1 - ρ) = 0 := by
    rw [riemannZeta_def_of_ne_zero h1ρ0, completedRiemannZeta_one_sub, hΛ, zero_div]
  simpa [map_sub, map_one, hζ1] using riemannZeta_conj (1 - ρ)

lemma card_zeros_band_le (T : ℝ) (hT : 2 ≤ T) :
    let B := {ρ : ℂ | ρ ∈ NPZ ∧ T ≤ ρ.im ∧ ρ.im < T + 1}
    B.Finite ∧ (B.ncard : ℝ) ≤ 2 * (Real.log (4 * (emConst * (T + 5) + 1)) / Real.log (9 / 8)) := by
  intro B
  let c : ℂ := 2 + ((T + 1 / 2 : ℝ) : ℂ) * I
  let r : ℝ := 8 / 5; let R : ℝ := 9 / 5; let M : ℝ := emConst * (T + 5) + 1
  have hM1 : 1 ≤ M := by linarith [mul_nonneg emConst_pos.le (by linarith : (0 : ℝ) ≤ T + 5)]
  have hB_fin : B.Finite :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).reProdIm (isCompact_Icc (a := T) (b := T + 1))).inter_riemannZetaZeros_finite.subset
      fun z hz ↦ ⟨⟨⟨hz.1.1.le, hz.1.2.1.le⟩, ⟨hz.2.1, hz.2.2.le⟩⟩, hz.1.2.2.2⟩
  have hball_re {z : ℂ} (hz : z ∈ closedBall c R) : (1 / 5 : ℝ) ≤ z.re ∧ (1 / 5 : ℝ) ≤ ‖z - 1‖ ∧ ‖z‖ ≤ T + 5 := by
    have hd : ‖z - c‖ ≤ 9 / 5 := by simpa [dist_eq_norm, R] using hz
    have hre : |z.re - 2| ≤ 9 / 5 := by simpa [c] using (abs_re_le_norm (z - c)).trans hd
    have him : |z.im - (T + 1 / 2)| ≤ 9 / 5 := by simpa [c] using (abs_im_le_norm (z - c)).trans hd
    refine ⟨by linarith [(abs_le.mp hre).1],
      (by linarith [(abs_le.mp him).1] : (1 / 5 : ℝ) ≤ z.im).trans ((le_abs_self _).trans (by simpa using abs_im_le_norm (z - 1))), ?_⟩
    have hc : ‖c‖ ≤ 2 + (T + 1 / 2) := (norm_add_le _ _).trans_eq (by
      rw [norm_mul, norm_I, mul_one, norm_real, norm_of_nonneg (by linarith)]; norm_num)
    have := norm_add_le (z - c) c; rw [sub_add_cancel] at this; linarith
  have han : AnalyticOnNhd ℂ riemannZeta (closedBall c |R|) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < R)]
    exact analyticOn_riemannZeta.mono fun z hz h1 ↦ by have := (hball_re hz).2.1; rw [h1, sub_self, norm_zero] at this; linarith
  have hfc : riemannZeta c ≠ 0 := fun h ↦ by
    have := norm_riemannZeta_two_add_im_ge (T + 1 / 2)
    change (1 / 4 : ℝ) ≤ ‖riemannZeta c‖ at this; rw [h, norm_zero] at this; linarith
  have hfb : ∀ z ∈ sphere c |R|, ‖riemannZeta z‖ ≤ M := fun z hz ↦ by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < R)] at hz
    have hb := hball_re (sphere_subset_closedBall hz)
    have := (norm_riemannZeta_le_of_re_ge hb.1 hb.2.1).trans (mul_le_mul_of_nonneg_left hb.2.2 emConst_pos.le)
    dsimp [M]; linarith
  have hjensen := han.sum_divisor_le (r := r) (by norm_num [r]) (by norm_num [r, R]) hM1 hfc hfb
  let B₁ := {ρ : ℂ | ρ ∈ B ∧ (1 / 2 : ℝ) ≤ ρ.re}
  have hB1_sub : B₁ ⊆ closedBall c |r| := fun z hz ↦ by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < r), mem_closedBall, dist_eq_norm]
    have hsq : ‖z - c‖ ^ 2 ≤ (8 / 5 : ℝ) ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      have hr1 := hz.2; have hr2 := hz.1.1.2.1; have hi1 := hz.1.2.1; have hi2 := hz.1.2.2
      simp only [sub_re, sub_im, c, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
      nlinarith
    dsimp [r]; nlinarith [norm_nonneg (z - c)]
  have hB1_card : (B₁.ncard : ℝ) ≤ Real.log (4 * M) / Real.log (9 / 8) := by
    have hanr : AnalyticOnNhd ℂ riemannZeta (closedBall c |r|) := han.mono (closedBall_subset_closedBall (by norm_num [r, R]))
    let D := MeromorphicOn.divisor riemannZeta (closedBall c |r|)
    have hdiv_ge (z : ℂ) (hz : z ∈ B₁) : (1 : ℤ) ≤ D z := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hanr (hB1_sub hz)]
      have hne : analyticOrderAt riemannZeta z ≠ ⊤ :=
        hanr.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c |r|).isPreconnected
          (mem_closedBall_self (abs_nonneg r)) (hB1_sub hz) (by rw [(hanr c (mem_closedBall_self (abs_nonneg r))).analyticOrderAt_eq_zero.mpr hfc]; simp)
      have hpos : 0 < analyticOrderAt riemannZeta z := pos_iff_ne_zero.mpr ((hanr z (hB1_sub hz)).analyticOrderAt_ne_zero.mpr hz.1.1.2.2.2)
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
      have hk1 : 1 ≤ k := by rw [← hk] at hpos; exact_mod_cast hpos
      rw [← hk]; simp only [ENat.map_natCast, WithTop.untop₀_coe]; exact_mod_cast hk1
    have hsupp : D.support.Finite := D.finiteSupport (isCompact_closedBall c |r|)
    have hB1_fin : B₁.Finite := hB_fin.subset fun _ hz ↦ hz.1
    have hsum_le : (B₁.ncard : ℤ) ≤ ∑ᶠ u, D u := by
      rw [← hB1_fin.coe_toFinset, ncard_coe_finset]
      calc (hB1_fin.toFinset.card : ℤ) = ∑ _ ∈ hB1_fin.toFinset, (1 : ℤ) := by simp
        _ ≤ ∑ u ∈ hB1_fin.toFinset, D u := sum_le_sum fun u hu ↦ hdiv_ge u (hB1_fin.mem_toFinset.mp hu)
        _ ≤ ∑ u ∈ hsupp.toFinset, D u := sum_le_sum_of_subset_of_nonneg
            (fun u hu ↦ hsupp.mem_toFinset.mpr (Function.mem_support.mpr (by have := hdiv_ge u (hB1_fin.mem_toFinset.mp hu); omega)))
            fun u _ _ ↦ MeromorphicOn.AnalyticOnNhd.divisor_nonneg hanr u
        _ = ∑ᶠ u, D u := (finsum_eq_sum_of_support_subset _ fun u hu ↦ hsupp.mem_toFinset.mpr hu).symm
    have hc4 : (1 / 4 : ℝ) ≤ ‖riemannZeta c‖ := norm_riemannZeta_two_add_im_ge (T + 1 / 2)
    have hlog_le : Real.log (M / ‖riemannZeta c‖) ≤ Real.log (4 * M) :=
      log_le_log (div_pos (by linarith) (by linarith)) ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
    calc (B₁.ncard : ℝ) ≤ (∑ᶠ u, D u : ℤ) := by exact_mod_cast hsum_le
      _ ≤ Real.log (M / ‖riemannZeta c‖) / Real.log (R / r) := hjensen
      _ ≤ Real.log (4 * M) / Real.log (9 / 8) := by
          rw [show R / r = 9 / 8 by norm_num [R, r]]; exact div_le_div_of_nonneg_right hlog_le (log_pos (by norm_num)).le
  let B₂ := {ρ : ℂ | ρ ∈ B ∧ ρ.re < 1 / 2}
  have hB2_card : B₂.ncard ≤ B₁.ncard :=
    ncard_le_ncard_of_injOn (fun z ↦ 1 - conj z)
      (fun z hz ↦ ⟨⟨one_sub_conj_mem_NPZ hz.1.1, by simp [hz.1.2.1], by simp [hz.1.2.2]⟩, by simp; linarith [hz.2]⟩)
      (fun _ _ _ _ h ↦ (starRingEnd ℂ).injective (sub_right_injective h)) (hB_fin.subset fun _ h ↦ h.1)
  have hBu : B = B₁ ∪ B₂ := by
    ext z; simp only [B₁, B₂, mem_union, mem_ofPred_eq]
    exact ⟨fun hz ↦ (le_or_gt (1 / 2) z.re).imp (And.intro hz) (And.intro hz), fun h ↦ h.elim And.left And.left⟩
  have hcard : B.ncard ≤ 2 * B₁.ncard := (hBu ▸ ncard_union_le B₁ B₂).trans (by omega)
  refine ⟨hB_fin, ?_⟩
  have hcardR : (B.ncard : ℝ) ≤ 2 * (B₁.ncard : ℝ) := by exact_mod_cast hcard
  linarith

lemma summable_inv_norm_sq : Summable (fun ρ : NPZ ↦ 1 / ‖ρ.1‖ ^ 2) := by
  let S (k : ℕ) : Set NPZ := {ρ | ⌊ρ.1.im⌋₊ = k}
  have hfin (k : ℕ) : (S k).Finite := by
    have hsub : Subtype.val '' S k ⊆ (Icc (0 : ℝ) 1 ×ℂ Icc (k : ℝ) (k + 1)) ∩ riemannZetaZeros := by
      rintro _ ⟨ρ, hρ, rfl⟩
      have hfl : (k : ℝ) ≤ ρ.1.im ∧ ρ.1.im < k + 1 := by
        rw [← (show ⌊ρ.1.im⌋₊ = k from hρ)]; exact ⟨Nat.floor_le ρ.2.2.2.1.le, Nat.lt_floor_add_one _⟩
      exact ⟨⟨⟨ρ.2.1.le, ρ.2.2.1.le⟩, ⟨hfl.1, hfl.2.le⟩⟩, ρ.2.2.2.2⟩
    exact ((isCompact_Icc.reProdIm isCompact_Icc).inter_riemannZetaZeros_finite.subset hsub).of_finite_image Subtype.val_injective.injOn
  have hsum_k : Summable fun k : ℕ ↦ ∑ ρ ∈ (hfin k).toFinset, (1 / ‖ρ.1‖ ^ 2) := by
    let C := 4 * (emConst * 6 + 1)
    have hC : 0 < C := by dsimp [C]; linarith [emConst_pos]
    refine (summable_nat_add_iff 2).mp <|
      ((summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left (4 / Real.log (9 / 8) * √C)).comp_injective
        (add_left_injective 2) |>.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦ by positivity) fun k ↦ ?_
    have hkpos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    have hcb := card_zeros_band_le ((k + 2 : ℕ) : ℝ) (by exact_mod_cast (by omega : 2 ≤ k + 2))
    have hinj : (hfin (k + 2)).toFinset.card ≤ {ρ : ℂ | ρ ∈ NPZ ∧ ((k + 2 : ℕ) : ℝ) ≤ ρ.im ∧ ρ.im < (k + 2 : ℕ) + 1}.ncard := by
      rw [← ncard_coe_finset]
      refine ncard_le_ncard_of_injOn Subtype.val (fun ρ hρ ↦ ?_) Subtype.val_injective.injOn hcb.1
      have hfl : ⌊ρ.1.im⌋₊ = k + 2 := (hfin (k + 2)).mem_toFinset.mp hρ
      exact ⟨ρ.2, hfl ▸ Nat.floor_le ρ.2.2.2.1.le, hfl ▸ Nat.lt_floor_add_one _⟩
    have hsum_le : ∑ ρ ∈ (hfin (k + 2)).toFinset, (1 / ‖ρ.1‖ ^ 2) ≤ ((hfin (k + 2)).toFinset.card : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 := by
      calc ∑ ρ ∈ (hfin (k + 2)).toFinset, (1 / ‖ρ.1‖ ^ 2)
          ≤ ∑ _ ∈ (hfin (k + 2)).toFinset, (1 / ((k + 2 : ℕ) : ℝ) ^ 2) := sum_le_sum fun ρ hρ ↦ by
            have hfl : ⌊ρ.1.im⌋₊ = k + 2 := (hfin (k + 2)).mem_toFinset.mp hρ
            have him : ((k + 2 : ℕ) : ℝ) ≤ ‖ρ.1‖ := (hfl ▸ Nat.floor_le ρ.2.2.2.1.le).trans ((le_abs_self _).trans (abs_im_le_norm ρ.1))
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    have hlog : Real.log (4 * (emConst * ((k + 2 : ℕ) + 5) + 1)) ≤ 2 * √C * √(k + 2 : ℕ) := by
      have harg : 4 * (emConst * ((k + 2 : ℕ) + 5) + 1) ≤ C * (k + 2 : ℕ) := by dsimp [C]; push_cast; nlinarith [emConst_pos]
      have h1 := log_le_sub_one_of_pos (sqrt_pos.mpr (mul_pos hC hkpos))
      rw [log_sqrt (mul_pos hC hkpos).le] at h1
      calc Real.log (4 * (emConst * ((k + 2 : ℕ) + 5) + 1))
          ≤ Real.log (C * (k + 2 : ℕ)) := log_le_log (by have := emConst_pos; positivity) harg
        _ ≤ 2 * √(C * (k + 2 : ℕ)) := by linarith
        _ = 2 * √C * √(k + 2 : ℕ) := by rw [sqrt_mul hC.le]; ring
    calc ∑ ρ ∈ (hfin (k + 2)).toFinset, (1 / ‖ρ.1‖ ^ 2)
        ≤ 2 * (Real.log (4 * (emConst * ((k + 2 : ℕ) + 5) + 1)) / Real.log (9 / 8)) / ((k + 2 : ℕ) : ℝ) ^ 2 :=
          hsum_le.trans (div_le_div_of_nonneg_right ((Nat.cast_le.mpr hinj).trans hcb.2) (by positivity))
      _ ≤ 2 * (2 * √C * √(k + 2 : ℕ) / Real.log (9 / 8)) / ((k + 2 : ℕ) : ℝ) ^ 2 := by
          have := log_pos (by norm_num : (1 : ℝ) < 9 / 8); gcongr
      _ = 4 / Real.log (9 / 8) * √C * (1 / ((k + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [sqrt_eq_rpow ((k + 2 : ℕ) : ℝ), show ((k + 2 : ℕ) : ℝ) ^ (2 : ℕ) = ((k + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) by
            rw [← rpow_add hkpos]; norm_num]
          field_simp [ne_of_gt (rpow_pos_of_pos hkpos (1 / 2 : ℝ)), ne_of_gt (rpow_pos_of_pos hkpos (3 / 2 : ℝ))]; ring
  refine summable_of_sum_le (c := ∑' k : ℕ, ∑ ρ ∈ (hfin k).toFinset, (1 / ‖ρ.1‖ ^ 2)) (fun _ ↦ by positivity) fun s ↦ ?_
  let K := s.image (fun ρ ↦ ⌊ρ.1.im⌋₊)
  calc ∑ ρ ∈ s, (1 / ‖ρ.1‖ ^ 2)
      ≤ ∑ k ∈ K, ∑ ρ ∈ (hfin k).toFinset, (1 / ‖ρ.1‖ ^ 2) := by
        rw [← sum_fiberwise_of_maps_to (g := fun ρ ↦ ⌊ρ.1.im⌋₊) (fun ρ hρ ↦ mem_image_of_mem (fun ρ : NPZ ↦ ⌊ρ.1.im⌋₊) hρ)]
        exact sum_le_sum fun k _ ↦ sum_le_sum_of_subset_of_nonneg (fun ρ hρ ↦ (hfin k).mem_toFinset.mpr (mem_filter.mp hρ).2) fun _ _ _ ↦ by positivity
    _ ≤ _ := hsum_k.sum_le_tsum K (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)

/- Section 3: Infinitely many nontrivial zeros via entire `F(s) = s(1 - s) Λ₀(s) - 1` -/

noncomputable def xiF (s : ℂ) : ℂ := s * (1 - s) * completedRiemannZeta₀ s - 1

lemma differentiable_xiF : Differentiable ℂ xiF :=
  ((differentiable_id.mul (differentiable_const 1 |>.sub differentiable_id)).mul differentiable_completedZeta₀).sub_const 1

lemma xiF_one_sub (s : ℂ) : xiF (1 - s) = xiF s := by
  dsimp [xiF]; rw [completedRiemannZeta₀_one_sub]; ring

lemma xiF_eq_completed {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xiF s = s * (1 - s) * completedRiemannZeta s := by
  dsimp [xiF]; rw [completedRiemannZeta_eq]; field_simp [h0, sub_ne_zero.mpr h1.symm]; ring

lemma xiF_zero_mem {s : ℂ} (hs : xiF s = 0) : s ∈ NPZ ∨ conj s ∈ NPZ := by
  have h0 : s ≠ 0 := fun h ↦ by simp [xiF, h] at hs
  have h1 : s ≠ 1 := fun h ↦ by simp [xiF, h] at hs
  rw [xiF_eq_completed h0 h1] at hs
  have hΛ : completedRiemannZeta s = 0 := (mul_eq_zero.mp hs).resolve_left (mul_ne_zero h0 (sub_ne_zero.mpr h1.symm))
  have hζ : riemannZeta s = 0 := by rw [riemannZeta_def_of_ne_zero h0, hΛ, zero_div]
  have hre1 : s.re < 1 := lt_of_not_ge fun hge ↦ riemannZeta_ne_zero_of_one_le_re hge hζ
  have hre0 : 0 < s.re := lt_of_not_ge fun hle ↦ riemannZeta_ne_zero_of_one_le_re (by simp; linarith : 1 ≤ (1 - s).re)
    (by rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr h1.symm), completedRiemannZeta_one_sub, hΛ, zero_div])
  have him : s.im ≠ 0 := fun hi ↦ riemannZeta_ne_zero_of_Ioo hre0 hre1 (by rwa [show (s.re : ℂ) = s from Complex.ext rfl (by simp [hi])])
  rcases lt_or_gt_of_ne him with hlt | hgt
  · exact Or.inr ⟨by simp [hre0], by simp [hre1], by simp [hlt], by rw [riemannZeta_conj, hζ, map_zero]⟩
  · exact Or.inl ⟨hre0, hre1, hgt, hζ⟩

lemma norm_Gamma_le_real_Gamma {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_)
  rw [norm_mul, norm_real, norm_of_nonneg (exp_pos _).le, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]

lemma real_Gamma_le_pow : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, (1 / 4 : ℝ) ≤ x → Real.Gamma x ≤ C * (x + 1) ^ (x + 1) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 5 / 4)).exists_bound_of_continuousOn
    (ContinuousOn.mono (f := Real.Gamma) (fun x hx ↦ (Real.differentiableAt_Gamma fun m ↦ by
      have : (0 : ℝ) < x := hx; linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt)
      fun x hx ↦ lt_of_lt_of_le (by norm_num) hx.1)
  let C := max M 1
  have hC1 : (0 : ℝ) < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC1, fun x hx ↦ ?_⟩
  have hstep : ∀ n : ℕ, ∀ y : ℝ, (1 / 4 : ℝ) ≤ y → y ≤ 5 / 4 → Real.Gamma (y + n) ≤ C * (y + n + 1) ^ (n : ℝ) := by
    intro n; induction n with
    | zero => intro y hy1 hy2; simp only [Nat.cast_zero, add_zero, rpow_zero, mul_one]
              exact (le_abs_self _).trans ((hM y ⟨hy1, hy2⟩).trans (le_max_left _ _))
    | succ n ih =>
      intro y hy1 hy2
      have hpos : (0 : ℝ) < y + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos1 : (0 : ℝ) < y + n + 1 + 1 := by linarith
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hpos.ne']
      calc (y + n) * Real.Gamma (y + n)
          ≤ (y + n + 1 + 1) * (C * (y + n + 1) ^ (n : ℝ)) := mul_le_mul (by linarith) (ih y hy1 hy2) (Real.Gamma_pos_of_pos hpos).le (by linarith)
        _ ≤ (y + n + 1 + 1) * (C * (y + n + 1 + 1) ^ (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith) (by linarith) (Nat.cast_nonneg n)) hC1.le) hpos1.le
        _ = C * (y + n + 1 + 1) ^ ((n : ℝ) + 1) := by rw [rpow_add_one hpos1.ne']; ring
  let n := ⌊x - 1 / 4⌋₊; let y := x - n
  have hfl1 : (n : ℝ) ≤ x - 1 / 4 := Nat.floor_le (by linarith)
  have hfl2 : x - 1 / 4 < n + 1 := Nat.lt_floor_add_one _
  have hyn : y + n = x := by dsimp [y]; ring
  calc Real.Gamma x = Real.Gamma (y + n) := by rw [hyn]
    _ ≤ C * (x + 1) ^ (n : ℝ) := by simpa [hyn] using hstep n y (by dsimp [y]; linarith) (by dsimp [y]; linarith)
    _ ≤ C * (x + 1) ^ (x + 1) := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hC1.le

lemma norm_xiF_growth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, ‖xiF s‖ ≤ C * rexp ((‖s‖ + 5) * Real.log (‖s‖ + 4)) := by
  obtain ⟨CΓ, hCΓ, hΓ⟩ := real_Gamma_le_pow
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (1 : ℂ) (1 / 2)).exists_bound_of_continuousOn differentiable_xiF.continuous.continuousOn
  let C1 := max (max M0 1) (4 * CΓ * emConst)
  have hC1 : 0 < C1 := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (le_max_left _ _)
  have hhalf (s : ℂ) (hre : (1 / 2 : ℝ) ≤ s.re) : ‖xiF s‖ ≤ C1 * rexp ((‖s‖ + 4) * Real.log (‖s‖ + 3)) := by
    by_cases h1 : ‖s - 1‖ ≤ 1 / 2
    · exact ((hM0 s (by simpa [mem_closedBall, dist_eq_norm] using h1)).trans ((le_max_left _ _).trans (le_max_left _ _))).trans
        (le_mul_of_one_le_right hC1.le (one_le_exp (mul_nonneg (by positivity) (log_nonneg (by linarith [norm_nonneg s])))))
    · push Not at h1
      have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hre; linarith
      have hs1 : s ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at h1; linarith
      have hre_le : s.re / 2 ≤ ‖s‖ := (div_le_self (by linarith) one_le_two).trans ((le_abs_self _).trans (abs_re_le_norm s))
      rw [xiF_eq_completed hs0 hs1, show completedRiemannZeta s = Gammaℝ s * riemannZeta s by
        rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by linarith))],
        Gammaℝ_def, norm_mul, norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos pi_pos]
      have hpi : π ^ ((-s / 2).re) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith [two_le_pi]) (by simp; linarith)
      have h1s : ‖1 - s‖ ≤ ‖s‖ + 1 := (norm_sub_le (1 : ℂ) s).trans (by rw [norm_one]; linarith)
      have hζ : ‖riemannZeta s‖ ≤ emConst * ‖s‖ := norm_riemannZeta_le_of_re_ge (by linarith) (by linarith)
      have hG : ‖Complex.Gamma (s / 2)‖ ≤ CΓ * (‖s‖ + 3) ^ (‖s‖ + 1) :=
        (norm_Gamma_le_real_Gamma (by simp; linarith)).trans <| (hΓ _ (by simp; linarith)).trans <|
          mul_le_mul_of_nonneg_left ((rpow_le_rpow (by simp; linarith) (by simp; linarith) (by simp; linarith)).trans
            (rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg s]) (by simp; linarith))) hCΓ.le
      have h3 : ‖s‖ * (‖s‖ + 1) * ‖s‖ ≤ (‖s‖ + 3) ^ (3 : ℝ) := by
        rw [show (‖s‖ + 3) ^ (3 : ℝ) = (‖s‖ + 3) ^ (3 : ℕ) by norm_cast]; nlinarith [norm_nonneg s]
      calc ‖s‖ * ‖1 - s‖ * (π ^ (-s / 2).re * ‖Complex.Gamma (s / 2)‖ * ‖riemannZeta s‖)
          ≤ ‖s‖ * (‖s‖ + 1) * (1 * (CΓ * (‖s‖ + 3) ^ (‖s‖ + 1)) * (emConst * ‖s‖)) := by gcongr
        _ = (CΓ * emConst) * ((‖s‖ * (‖s‖ + 1) * ‖s‖) * (‖s‖ + 3) ^ (‖s‖ + 1)) := by ring
        _ ≤ C1 * ((‖s‖ + 3) ^ (3 : ℝ) * (‖s‖ + 3) ^ (‖s‖ + 1)) := by
            gcongr; exact (by nlinarith [hCΓ, emConst_pos] : CΓ * emConst ≤ 4 * CΓ * emConst).trans (le_max_right _ _)
        _ = C1 * rexp ((‖s‖ + 4) * Real.log (‖s‖ + 3)) := by
            rw [← rpow_add (by linarith [norm_nonneg s]), rpow_def_of_pos (by linarith [norm_nonneg s])]; congr 2; ring
  refine ⟨C1, hC1, fun s ↦ ?_⟩
  by_cases hre : (1 / 2 : ℝ) ≤ s.re
  · exact (hhalf s hre).trans <| mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul (by linarith) (log_le_log (by linarith [norm_nonneg s]) (by linarith))
        (log_nonneg (by linarith [norm_nonneg s])) (by positivity))) hC1.le
  · have h1n : ‖1 - s‖ ≤ ‖s‖ + 1 := (norm_sub_le (1 : ℂ) s).trans (by rw [norm_one]; linarith)
    rw [← xiF_one_sub s]
    exact (hhalf (1 - s) (by simp; linarith)).trans <| mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul (by linarith) (log_le_log (by linarith [norm_nonneg (1 - s)]) (by linarith))
        (log_nonneg (by linarith [norm_nonneg (1 - s)])) (by positivity))) hC1.le

lemma factor_single_zero (z₀ : ℂ) : ∀ (m : ℕ) (f : ℂ → ℂ), Differentiable ℂ f →
    analyticOrderAt f z₀ = m → ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g z₀ ≠ 0 ∧ ∀ z, f z = (z - z₀) ^ m * g z := by
  intro m; induction m with
  | zero => intro f hf hord; exact ⟨f, hf, (hf.analyticAt z₀).analyticOrderAt_eq_zero.mp hord, fun _ ↦ by simp⟩
  | succ m ih =>
    intro f hf hord
    have hf0 : f z₀ = 0 := (hf.analyticAt z₀).analyticOrderAt_ne_zero.mp (by rw [hord]; simp)
    let f₁ := dslope f z₀
    have hf1 : Differentiable ℂ f₁ := by rw [← differentiableOn_univ]; exact (differentiableOn_dslope univ_mem).mpr hf.differentiableOn
    have hfac (z : ℂ) : f z = (z - z₀) * f₁ z := (sub_smul_dslope_of_zero hf0 z).symm
    have hord1 : analyticOrderAt f₁ z₀ = m := by
      have hmul : analyticOrderAt f z₀ = analyticOrderAt (fun z ↦ z - z₀) z₀ + analyticOrderAt f₁ z₀ := by
        rw [show f = (fun z ↦ z - z₀) * f₁ from funext hfac]; exact analyticOrderAt_mul (by fun_prop) (hf1.analyticAt z₀)
      rw [hord, show analyticOrderAt (fun z ↦ z - z₀) z₀ = 1 by simp] at hmul
      cases h : analyticOrderAt f₁ z₀ with
      | top => rw [h] at hmul; simp at hmul
      | coe k =>
        rw [h] at hmul
        have : m + 1 = 1 + k := by exact_mod_cast hmul
        exact congrArg Nat.cast (by omega)
    obtain ⟨g, hg, hg0, hgf⟩ := ih f₁ hf1 hord1
    exact ⟨g, hg, hg0, fun z ↦ by rw [hfac z, hgf z, pow_succ']; ring⟩

lemma exists_poly_mul_ne_zero (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hf0 : ∃ z, f z ≠ 0) (hfin : {z | f z = 0}.Finite) :
    ∃ (L : List ℂ) (G : ℂ → ℂ), Differentiable ℂ G ∧ (∀ z, G z ≠ 0) ∧ ∀ z, f z = (L.map (z - ·)).prod * G z := by
  classical
  suffices ∀ (T : Finset ℂ) (f : ℂ → ℂ), Differentiable ℂ f → (∃ z, f z ≠ 0) → {z | f z = 0} ⊆ T →
      ∃ (L : List ℂ) (G : ℂ → ℂ), Differentiable ℂ G ∧ (∀ z, G z ≠ 0) ∧ ∀ z, f z = (L.map (z - ·)).prod * G z from
    this hfin.toFinset f hf hf0 fun _ hz ↦ hfin.mem_toFinset.mpr hz
  intro T; induction T using Finset.induction_on with
  | empty => intro f hf _ hsub; exact ⟨[], f, hf, fun z hz ↦ by have := hsub hz; simp at this, fun _ ↦ by simp⟩
  | @insert z₀ T _ ih =>
    intro f hf ⟨w, hw⟩ hsub
    have hne : analyticOrderAt f z₀ ≠ ⊤ :=
      (hf.differentiableOn.analyticOnNhd isOpen_univ).analyticOrderAt_ne_top_of_isPreconnected
        isPreconnected_univ (mem_univ w) (mem_univ z₀) (by rw [(hf.analyticAt w).analyticOrderAt_eq_zero.mpr hw]; simp)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    obtain ⟨f₁, hf1, hf1z₀, hfac⟩ := factor_single_zero z₀ m f hf hm.symm
    have hsub1 : {z | f₁ z = 0} ⊆ T := fun z hz ↦
      (Finset.mem_insert.mp (hsub (show f z = 0 by rw [hfac z, hz, mul_zero]))).resolve_left fun h ↦ hf1z₀ (h ▸ hz)
    obtain ⟨L, G, hG, hG0, hGeq⟩ := ih f₁ hf1 ⟨z₀, hf1z₀⟩ hsub1
    exact ⟨List.replicate m z₀ ++ L, G, hG, hG0, fun z ↦ by
      rw [hfac z, hGeq z, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, mul_assoc]⟩

lemma exists_exp_eq (G : ℂ → ℂ) (hG : Differentiable ℂ G) (hG0 : ∀ z, G z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, G z = cexp (g z) := by
  let φ : ℂ → ℂ := fun z ↦ deriv G z / G z
  have hφ : Differentiable ℂ φ := hG.deriv.div hG hG0
  let g : ℂ → ℂ := fun z ↦ Complex.log (G 0) + ∫ t : ℝ in (0 : ℝ)..1, z * φ (t * z)
  have hg_deriv (z₀ : ℂ) : HasDerivAt g (φ z₀) z₀ := by
    let F : ℂ → ℝ → ℂ := fun z t ↦ z * φ (t * z)
    let F' : ℂ → ℝ → ℂ := fun z t ↦ φ (t * z) + t * z * deriv φ (t * z)
    have hcontF (z : ℂ) : Continuous (F z) := continuous_const.mul (hφ.continuous.comp (continuous_ofReal.mul continuous_const))
    have hcontF'z (z : ℂ) : Continuous (F' z) :=
      (hφ.continuous.comp (continuous_ofReal.mul continuous_const)).add
        ((continuous_ofReal.mul continuous_const).mul (hφ.deriv.continuous.comp (continuous_ofReal.mul continuous_const)))
    have hcontF' : Continuous (fun p : ℂ × ℝ ↦ F' p.1 p.2) :=
      (hφ.continuous.comp ((continuous_ofReal.comp continuous_snd).mul continuous_fst)).add
        (((continuous_ofReal.comp continuous_snd).mul continuous_fst).mul
          (hφ.deriv.continuous.comp ((continuous_ofReal.comp continuous_snd).mul continuous_fst)))
    obtain ⟨B, hB⟩ := ((isCompact_closedBall z₀ 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hcontF'.continuousOn
    have hint := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun _ ↦ B) (closedBall_mem_nhds z₀ zero_lt_one)
      (Eventually.of_forall fun z ↦ (hcontF z).aestronglyMeasurable) ((hcontF z₀).intervalIntegrable 0 1)
      (hcontF'z z₀).aestronglyMeasurable
      (ae_of_all _ fun t ht z hz ↦ by rw [uIoc_of_le zero_le_one] at ht; exact hB (z, t) ⟨hz, ⟨ht.1.le, ht.2⟩⟩)
      (intervalIntegrable_const (μ := volume))
      (ae_of_all _ fun t _ z _ ↦ by
        have h1 : HasDerivAt (fun w : ℂ ↦ (t : ℂ) * w) (t : ℂ) z := ((hasDerivAt_id z).const_mul (t : ℂ)).congr_deriv (mul_one _)
        have h2 : HasDerivAt (fun w : ℂ ↦ φ ((t : ℂ) * w)) (deriv φ ((t : ℂ) * z) * (t : ℂ)) z := (hφ.differentiableAt.hasDerivAt).comp z h1
        exact ((hasDerivAt_id z).mul h2).congr_deriv (by dsimp [F']; ring))
    have hftc : (∫ t : ℝ in (0 : ℝ)..1, F' z₀ t) = φ z₀ := by
      have hderiv_t : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ (u : ℂ) * φ ((u : ℂ) * z₀)) (F' z₀ t) t := fun t _ ↦ by
        have hC : HasDerivAt (fun u : ℂ ↦ u * φ (u * z₀)) (1 * φ ((t : ℂ) * z₀) + (t : ℂ) * (deriv φ ((t : ℂ) * z₀) * z₀)) (t : ℂ) :=
          (hasDerivAt_id (t : ℂ)).mul ((hφ.differentiableAt.hasDerivAt).comp (t : ℂ) (((hasDerivAt_id (t : ℂ)).mul_const z₀).congr_deriv (one_mul _)))
        exact hC.comp_ofReal.congr_deriv (by dsimp [F']; ring)
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t ((hcontF'z z₀).intervalIntegrable 0 1)
    exact (hint.2.const_add (Complex.log (G 0))).congr_deriv hftc
  have hconst (z : ℂ) : G z * cexp (-g z) = 1 := by
    have hder (w : ℂ) : HasDerivAt (fun u ↦ G u * cexp (-g u)) 0 w :=
      ((hG.differentiableAt.hasDerivAt).mul ((hg_deriv w).neg.cexp)).congr_deriv (by dsimp [φ]; field_simp [hG0 w]; ring)
    rw [is_const_of_deriv_eq_zero (fun w ↦ (hder w).differentiableAt) (fun w ↦ (hder w).deriv) z 0]
    simp [g, Complex.exp_neg, Complex.exp_log (hG0 0), mul_inv_cancel₀ (hG0 0)]
  exact ⟨g, fun z ↦ (hg_deriv z).differentiableAt, fun z ↦ by
    calc G z = G z * cexp (-g z) * cexp (g z) := by rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = cexp (g z) := by rw [hconst z, one_mul]⟩

lemma entire_affine_of_re_le (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    {A : ℝ} (hre : ∀ z : ℂ, (g z).re ≤ A + (‖z‖ + 5) * Real.log (‖z‖ + 4)) :
    ∀ z : ℂ, g z = g 0 + deriv g 0 * z := by
  let h : ℂ → ℂ := fun z ↦ g z - g 0
  have hh : Differentiable ℂ h := hg.sub_const _
  have hh0 : h 0 = 0 := sub_self _
  let q : ℂ → ℂ := dslope (dslope h 0) 0
  have hq0 (z₀ : ℂ) : q z₀ = 0 := by
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    let K : ℝ := |A| + |(g 0).re| + 1
    have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg A, abs_nonneg (g 0).re]
    have hlim : Tendsto (fun R : ℝ ↦ 16 * (K + (R + 5) * Real.log (R + 4)) / R ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ 16 * K / R ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have hlog : Tendsto (fun R : ℝ ↦ Real.log (R + 4) / (R + 4)) atTop (𝓝 0) :=
        ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (4 : ℝ))))).congr fun R ↦ by simp
      have h5 : Tendsto (fun R : ℝ ↦ 1 + 5 / R) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R : ℝ ↦ (5 : ℝ) / R) atTop (𝓝 0))
      have h4 : Tendsto (fun R : ℝ ↦ 1 + 4 / R) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R : ℝ ↦ (4 : ℝ) / R) atTop (𝓝 0))
      have h2 : Tendsto (fun R : ℝ ↦ 16 * ((1 + 5 / R) * (1 + 4 / R)) * (Real.log (R + 4) / (R + 4))) atTop (𝓝 0) := by
        simpa using ((h5.mul h4).const_mul 16).mul hlog
      have h12 : Tendsto (fun R : ℝ ↦ 16 * K / R ^ 2 + 16 * ((1 + 5 / R) * (1 + 4 / R)) * (Real.log (R + 4) / (R + 4))) atTop (𝓝 0) := by
        simpa using h1.add h2
      refine h12.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      field_simp [hR.ne', (by linarith : R + 4 ≠ 0)]
    obtain ⟨R, hR⟩ := ((hlim.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop (max (2 * ‖z₀‖ + 1) 2))).exists
    have hR0 : 0 < R := lt_of_lt_of_le (by positivity) (le_trans (le_max_right _ _) hR.2.le)
    have hzR : z₀ ∈ ball (0 : ℂ) (R / 2) := by rw [mem_ball_zero_iff]; linarith [lt_of_le_of_lt (le_max_left _ _) hR.2]
    let M : ℝ := K + (R + 5) * Real.log (R + 4)
    have hM0 : 0 < M := add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (by linarith) (log_nonneg (by linarith)))
    have hh_re (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : (h z).re ≤ M := by
      have hzR' : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
      have h1 : (h z).re ≤ A - (g 0).re + (‖z‖ + 5) * Real.log (‖z‖ + 4) := by have := hre z; simp only [h, sub_re]; linarith
      have h2 : (‖z‖ + 5) * Real.log (‖z‖ + 4) ≤ (R + 5) * Real.log (R + 4) :=
        mul_le_mul (by linarith) (log_le_log (by linarith [norm_nonneg z]) (by linarith)) (log_nonneg (by linarith [norm_nonneg z])) (by linarith)
      dsimp [M, K]; linarith [le_abs_self A, neg_le_abs (g 0).re]
    let w : ℂ → ℂ := fun z ↦ h z / (2 * (M : ℂ) - h z)
    have hden (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : (2 * (M : ℂ) - h z) ≠ 0 := fun h0 ↦ by
      have := congrArg re h0; simp only [sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero, zero_re] at this
      linarith [hh_re z hz]
    have hw_diff : DifferentiableOn ℂ w (ball 0 R) := hh.differentiableOn.div ((differentiableOn_const _).sub hh.differentiableOn) hden
    have hw_maps : MapsTo w (ball 0 R) (closedBall (w 0) 1) := fun z hz ↦ by
      rw [show w 0 = 0 by simp [w, hh0], mem_closedBall_zero_iff, norm_div, div_le_one (norm_pos_iff.mpr (hden z hz))]
      have hsq : ‖h z‖ ^ 2 ≤ ‖2 * (M : ℂ) - h z‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
        simp only [sub_re, sub_im, mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, mul_zero, sub_zero]; nlinarith [hh_re z hz]
      nlinarith [norm_nonneg (h z), norm_nonneg (2 * (M : ℂ) - h z)]
    have hh_bnd : MapsTo h (ball 0 (R / 2)) (closedBall (h 0) (2 * M)) := fun z hz ↦ by
      have hz' : z ∈ ball (0 : ℂ) R := ball_subset_ball (by linarith) hz
      have hwz : ‖w z‖ ≤ 1 / 2 := by
        have hd := dist_le_div_mul_dist_of_mapsTo_ball hw_diff hw_maps hz'
        rw [show w 0 = 0 by simp [w, hh0], dist_zero_right, dist_zero_right] at hd
        exact hd.trans ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (by positivity)).trans_eq (by field_simp [hR0.ne']))
      have h1w : (1 / 2 : ℝ) ≤ ‖1 + w z‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-w z); rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
      have heq : h z = 2 * (M : ℂ) * w z / (1 + w z) := by
        dsimp [w]; field_simp [hden z hz', (norm_pos_iff.mp (by linarith) : 1 + w z ≠ 0), ofReal_ne_zero.mpr hM0.ne']; ring
      rw [hh0, mem_closedBall_zero_iff, heq, norm_div, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_real, norm_of_nonneg hM0.le,
        div_le_iff₀ (by linarith)]; nlinarith
    have hd1 : MapsTo (dslope h 0) (ball 0 (R / 2)) (closedBall (dslope h 0 0) (8 * M / R)) := fun z hz ↦ by
      rw [mem_closedBall, dist_eq_norm]
      have hb1 := norm_dslope_le_div_of_mapsTo_ball hh.differentiableOn hh_bnd hz
      have hb0 := norm_dslope_le_div_of_mapsTo_ball hh.differentiableOn hh_bnd (mem_ball_self (half_pos hR0))
      have := (norm_sub_le _ _).trans (add_le_add hb1 hb0); linarith [show 2 * M / (R / 2) + 2 * M / (R / 2) = 8 * M / R by ring]
    have hq_le := norm_dslope_le_div_of_mapsTo_ball ((differentiableOn_dslope (ball_mem_nhds 0 (half_pos hR0))).mpr hh.differentiableOn) hd1 hzR
    linarith [hR.1, show (8 * M / R) / (R / 2) = 16 * M / R ^ 2 by ring]
  intro z
  have h1 := sub_smul_dslope (dslope h 0) 0 z
  rw [show dslope (dslope h 0) 0 z = q z from rfl, hq0 z, smul_zero, dslope_same] at h1
  have h3 := sub_smul_dslope h 0 z
  rw [sub_eq_zero.mp h1.symm, sub_zero, hh0, sub_zero, smul_eq_mul, show deriv h 0 = deriv g 0 by simp [h]] at h3
  dsimp [h] at h3; linear_combination -h3

lemma nontrivialPosZeros_infinite : NPZ.Infinite := by
  intro hfin
  have hZfin : {s : ℂ | xiF s = 0}.Finite := (hfin.union (hfin.image (starRingEnd ℂ))).subset fun s hs ↦
    (xiF_zero_mem hs).elim Or.inl fun h ↦ Or.inr ⟨conj s, h, by simp⟩
  obtain ⟨L, G, hG, hG0, hfac⟩ := exists_poly_mul_ne_zero xiF differentiable_xiF ⟨0, by simp [xiF]⟩ hZfin
  obtain ⟨g, hg, hGexp⟩ := exists_exp_eq G hG hG0
  obtain ⟨Cξ, hCξ, hξb⟩ := norm_xiF_growth
  let P : ℂ → ℂ := fun z ↦ (L.map (z - ·)).prod
  let R₀ : ℝ := 1 + (L.map (‖·‖)).sum
  have hLnn : ∀ x ∈ L.map (‖·‖), 0 ≤ x := fun _ hx ↦ by rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; exact norm_nonneg p
  have hR₀ : 1 ≤ R₀ := by dsimp [R₀]; linarith [List.sum_nonneg hLnn]
  have hP1 (z : ℂ) (hz : R₀ ≤ ‖z‖) : 1 ≤ ‖P z‖ := by
    have haux : ∀ M : List ℂ, (∀ p ∈ M, ‖p‖ + 1 ≤ ‖z‖) → 1 ≤ ‖(M.map (z - ·)).prod‖ := fun M ↦ by
      induction M with
      | nil => intro _; simp
      | cons p M ih =>
        intro hp; rw [List.map_cons, List.prod_cons, norm_mul]
        exact one_le_mul_of_one_le_of_one_le (by linarith [norm_sub_norm_le z p, hp p List.mem_cons_self])
          (ih fun q hq ↦ hp q (List.mem_cons_of_mem _ hq))
    exact haux L fun p hp ↦ by dsimp [R₀] at hz; linarith [List.single_le_sum hLnn ‖p‖ (List.mem_map_of_mem hp)]
  have hPub (z : ℂ) : ‖P z‖ ≤ (‖z‖ + R₀) ^ L.length := by
    have haux : ∀ M : List ℂ, (∀ p ∈ M, ‖p‖ ≤ R₀) → ‖(M.map (z - ·)).prod‖ ≤ (‖z‖ + R₀) ^ M.length := fun M ↦ by
      induction M with
      | nil => intro _; simp
      | cons p M ih =>
        intro hp; rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
        exact mul_le_mul ((norm_sub_le z p).trans (by linarith [hp p List.mem_cons_self]))
          (ih fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)) (norm_nonneg _) (by positivity)
    exact haux L fun p hp ↦ by dsimp [R₀]; linarith [List.single_le_sum hLnn ‖p‖ (List.mem_map_of_mem hp)]
  obtain ⟨MG, hMG⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn hG.continuous.continuousOn
  have hre_g (z : ℂ) : (g z).re ≤ Real.log (max Cξ (max MG 1)) + (‖z‖ + 5) * Real.log (‖z‖ + 4) := by
    have hpos : 0 < max Cξ (max MG 1) := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (le_max_right _ _)
    have hG_le : ‖G z‖ ≤ max Cξ (max MG 1) * rexp ((‖z‖ + 5) * Real.log (‖z‖ + 4)) := by
      by_cases hz : R₀ ≤ ‖z‖
      · exact ((by rw [hfac z, norm_mul]; exact le_mul_of_one_le_left (norm_nonneg _) (hP1 z hz) : ‖G z‖ ≤ ‖xiF z‖).trans (hξb z)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
      · exact ((hMG z (mem_closedBall_zero_iff.mpr (le_of_not_ge hz))).trans ((le_max_left _ _).trans (le_max_right _ _))).trans
          (le_mul_of_one_le_right hpos.le (one_le_exp (mul_nonneg (by positivity) (log_nonneg (by linarith [norm_nonneg z])))))
    rw [← exp_le_exp, Real.exp_add, exp_log hpos, ← norm_exp, ← hGexp z]; exact hG_le
  have haff := entire_affine_of_re_le g hg hre_g
  let a := deriv g 0; let b := g 0; let d := L.length
  let K : ℝ := 2 ^ d * π * rexp (2 * ‖a‖)
  have hK0 : 0 < K := by positivity
  let D : ℝ := (R₀ + 2) ^ d * rexp b.re * K + 1
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hbound (n : ℕ) (hn : 1 ≤ n) : (Nat.factorial n : ℝ) ≤ (R₀ + 2) ^ d * rexp b.re * K * K ^ n := by
    let s : ℂ := ((2 * (n + 1) : ℕ) : ℂ)
    have hs_re : s.re = 2 * (n + 1 : ℝ) := by simp [s]
    have hs_norm : ‖s‖ = 2 * (n + 1 : ℝ) := by simp [s]; norm_cast
    have hs0 : s ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs1 : s ≠ 1 := fun h ↦ by have := congrArg re h; simp [s] at this; linarith
    have hζ1 : (1 : ℝ) ≤ ‖riemannZeta s‖ := by
      have hs1' : 1 < s.re := by rw [hs_re]; linarith
      have hsum : Summable fun k : ℕ ↦ 1 / (k + 1 : ℝ) ^ (2 * (n + 1) : ℕ) := by
        exact_mod_cast (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (by omega : 1 < 2 * (n + 1)))
      have hre_z : (riemannZeta s).re = ∑' k : ℕ, 1 / (k + 1 : ℝ) ^ (2 * (n + 1) : ℕ) := by
        rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1', show (∑' k : ℕ, 1 / (k + 1 : ℂ) ^ s) =
          ((∑' k : ℕ, 1 / (k + 1 : ℝ) ^ (2 * (n + 1) : ℕ) : ℝ) : ℂ) by
            rw [ofReal_tsum]; congr 1 with k; dsimp only [s]; rw [cpow_natCast]; push_cast; rfl, ofReal_re]
      have hge1 : 1 ≤ (riemannZeta s).re := by
        rw [hre_z, hsum.tsum_eq_zero_add]
        have hnn : 0 ≤ ∑' k : ℕ, 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ (2 * (n + 1) : ℕ) := tsum_nonneg fun _ ↦ by positivity
        simpa using le_add_of_nonneg_right (a := (1 : ℝ)) hnn
      exact hge1.trans ((le_abs_self _).trans (abs_re_le_norm _))
    have hlow : π ^ (-(n + 1 : ℝ)) * (Nat.factorial n : ℝ) ≤ ‖xiF s‖ := by
      rw [xiF_eq_completed hs0 hs1, show completedRiemannZeta s = Gammaℝ s * riemannZeta s by
        rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by rw [hs_re]; positivity))],
        Gammaℝ_def, norm_mul, norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos pi_pos,
        show (-s / 2).re = -(n + 1 : ℝ) by simp [hs_re]; ring, show s / 2 = ((n : ℂ) + 1) by simp [s],
        Complex.Gamma_nat_eq_factorial, show (‖(Nat.factorial n : ℂ)‖ : ℝ) = Nat.factorial n from Complex.norm_natCast _]
      have hs_ge1 : (1 : ℝ) ≤ ‖s‖ := by rw [hs_norm]; linarith
      have h1s_ge1 : (1 : ℝ) ≤ ‖1 - s‖ :=
        (by linarith : (1 : ℝ) ≤ 2 * (n : ℝ) + 1).trans ((by rw [hs_re, abs_of_nonpos (by linarith)]; linarith : 2 * (n : ℝ) + 1 ≤ |1 - s.re|).trans
          (by simpa using abs_re_le_norm (1 - s)))
      calc π ^ (-(n + 1 : ℝ)) * (Nat.factorial n : ℝ) = 1 * 1 * (π ^ (-(n + 1 : ℝ)) * (Nat.factorial n : ℝ) * 1) := by ring
        _ ≤ ‖s‖ * ‖1 - s‖ * (π ^ (-(n + 1 : ℝ)) * (Nat.factorial n : ℝ) * ‖riemannZeta s‖) := by gcongr
    have hupp : ‖xiF s‖ ≤ ((R₀ + 2) * 2 ^ (n + 1)) ^ d * (rexp b.re * (rexp (2 * ‖a‖)) ^ (n + 1)) := by
      rw [hfac s, hGexp s, norm_mul, norm_exp, haff s]
      have hre_u : (b + a * s).re ≤ b.re + (n + 1 : ℝ) * (2 * ‖a‖) := by
        have : (a * s).re ≤ ‖a‖ * (2 * (n + 1 : ℝ)) := ((le_abs_self _).trans (abs_re_le_norm _)).trans_eq (by rw [norm_mul, hs_norm])
        rw [add_re]; linarith
      have hP2 : ‖s‖ + R₀ ≤ (R₀ + 2) * 2 ^ (n + 1) := by
        have h2n : (n + 1 : ℝ) ≤ 2 ^ (n + 1) := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n + 1))
        rw [hs_norm]; nlinarith
      calc ‖P s‖ * rexp (b + a * s).re
          ≤ (‖s‖ + R₀) ^ d * rexp (b.re + (n + 1 : ℝ) * (2 * ‖a‖)) := mul_le_mul (hPub s) (exp_le_exp.mpr hre_u) (exp_pos _).le (by positivity)
        _ ≤ ((R₀ + 2) * 2 ^ (n + 1)) ^ d * (rexp b.re * rexp (2 * ‖a‖) ^ (n + 1)) := by rw [Real.exp_add, ← Real.exp_nat_mul]; gcongr; norm_cast
    have hpi_mul : π ^ (-(n + 1 : ℝ)) * π ^ (n + 1) = 1 := by
      rw [← rpow_natCast, ← rpow_add pi_pos, show -(n + 1 : ℝ) + ((n + 1 : ℕ) : ℝ) = 0 by push_cast; ring, rpow_zero]
    have hmul := mul_le_mul_of_nonneg_left (hlow.trans hupp) (pow_nonneg pi_pos.le (n + 1))
    rw [← mul_assoc, mul_comm (π ^ (n + 1)), hpi_mul, one_mul] at hmul
    refine hmul.trans_eq ?_
    dsimp [K]
    rw [mul_pow, show ((2 : ℝ) ^ (n + 1)) ^ d = (2 ^ d) ^ (n + 1) by rw [← pow_mul, mul_comm, pow_mul], pow_succ, mul_pow, mul_pow]; ring
  obtain ⟨n, hn⟩ := (((FloorSemiring.tendsto_pow_div_factorial_atTop K).eventually (gt_mem_nhds (inv_pos.mpr hDpos))).and
    (eventually_ge_atTop 1)).exists
  have hlt : K ^ n / (Nat.factorial n : ℝ) < D⁻¹ := hn.1
  rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))] at hlt
  have h1 := mul_lt_mul_of_pos_left hlt hDpos
  rw [← mul_assoc, mul_inv_cancel₀ hDpos.ne', one_mul] at h1
  dsimp [D] at h1; nlinarith [hbound n hn.2, pow_pos hK0 n]

/- Section 4: Summability of Li's series and the forward direction `RH → ∀ n > 0, 0 < lambda n` -/

lemma one_sub_pow_eq (u : ℂ) : ∀ n : ℕ,
    1 - (1 - u) ^ n = n * u - u ^ 2 * ∑ k ∈ range n, ∑ j ∈ range k, (1 - u) ^ j := by
  have hgeo (m : ℕ) : 1 - (1 - u) ^ m = u * ∑ j ∈ range m, (1 - u) ^ j := by
    induction m with
    | zero => simp
    | succ m ihm => rw [sum_range_succ, mul_add, ← ihm, pow_succ]; ring
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show 1 - (1 - u) ^ n * (1 - u) = (1 - (1 - u) ^ n) + u * (1 - u) ^ n by ring,
      ih, sum_range_succ, mul_add, Nat.cast_add, Nat.cast_one]
    linear_combination -u * hgeo n

lemma li_term_abs_le {ρ : ℂ} (hρ : ρ ∈ NPZ) {b : ℝ} (hb1 : 1 ≤ b) (hwb : ‖1 - 1 / ρ‖ ≤ b) (n : ℕ) :
    |2 * (1 - (1 - 1 / ρ) ^ n).re| ≤ 2 * ((n : ℝ) + (n : ℝ) ^ 2 * b ^ n) / ‖ρ‖ ^ 2 := by
  have hre_inv : |(1 / ρ).re| ≤ 1 / ‖ρ‖ ^ 2 := by
    rw [one_div, inv_re, normSq_eq_norm_sq, abs_div, abs_of_pos hρ.1, abs_of_nonneg (sq_nonneg _)]
    exact div_le_div_of_nonneg_right hρ.2.1.le (sq_nonneg _)
  have hsum_b : ‖∑ k ∈ range n, ∑ j ∈ range k, (1 - 1 / ρ) ^ j‖ ≤ (n : ℝ) ^ 2 * b ^ n := by
    calc ‖∑ k ∈ range n, ∑ j ∈ range k, (1 - 1 / ρ) ^ j‖
        ≤ ∑ k ∈ range n, ∑ j ∈ range k, ‖(1 - 1 / ρ) ^ j‖ := (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ _ ∈ range n, ∑ _ ∈ range n, b ^ n := sum_le_sum fun k hk ↦
          (sum_le_sum fun j hj ↦ by
            rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hwb j).trans
              (pow_le_pow_right₀ hb1 (le_of_lt (lt_trans (mem_range.mp hj) (mem_range.mp hk))))).trans
            (sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hk).le) fun _ _ _ ↦ by positivity)
      _ = (n : ℝ) ^ 2 * b ^ n := by simp [sq, mul_assoc]
  rw [one_sub_pow_eq (1 / ρ) n, sub_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero, abs_mul, abs_of_pos zero_lt_two]
  have h2 : |((1 / ρ) ^ 2 * ∑ k ∈ range n, ∑ j ∈ range k, (1 - 1 / ρ) ^ j).re| ≤ (n : ℝ) ^ 2 * b ^ n / ‖ρ‖ ^ 2 :=
    ((abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_pow, norm_div, norm_one, one_div_pow])).trans
      ((mul_le_mul_of_nonneg_left hsum_b (by positivity)).trans_eq (by ring))
  calc 2 * |(n : ℝ) * (1 / ρ).re - ((1 / ρ) ^ 2 * _).re|
      ≤ 2 * (|(n : ℝ) * (1 / ρ).re| + |((1 / ρ) ^ 2 * _).re|) := by gcongr; exact abs_sub _ _
    _ ≤ 2 * ((n : ℝ) * (1 / ‖ρ‖ ^ 2) + (n : ℝ) ^ 2 * b ^ n / ‖ρ‖ ^ 2) := by
        gcongr; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]; exact mul_le_mul_of_nonneg_left hre_inv (Nat.cast_nonneg n)
    _ = 2 * ((n : ℝ) + (n : ℝ) ^ 2 * b ^ n) / ‖ρ‖ ^ 2 := by ring

lemma summable_li_term (n : ℕ) : Summable (fun ρ : NPZ ↦ 2 * (1 - (1 - 1 / ρ.1) ^ n).re) := by
  have hBfin : {ρ : NPZ | ‖ρ.1‖ < 1}.Finite :=
    ((isCompact_closedBall (0 : ℂ) 1).inter_riemannZetaZeros_finite.subset
      (by rintro _ ⟨ρ, hρ, rfl⟩; exact ⟨mem_closedBall_zero_iff.mpr (le_of_lt hρ), ρ.2.2.2.2⟩)).of_finite_image Subtype.val_injective.injOn
  refine Summable.of_norm_bounded_eventually (summable_inv_norm_sq.mul_left (2 * ((n : ℝ) + (n : ℝ) ^ 2 * 2 ^ n))) ?_
  filter_upwards [hBfin.compl_mem_cofinite] with ρ hρ
  have hge1 : 1 ≤ ‖ρ.1‖ := not_lt.mp hρ
  have hw2 : ‖1 - 1 / ρ.1‖ ≤ 2 :=
    ((norm_sub_le _ _).trans_eq (by rw [norm_one, norm_div, norm_one])).trans
      ((add_le_add le_rfl (div_le_one_of_le₀ hge1 (by positivity))).trans_eq (by norm_num))
  rw [Real.norm_eq_abs]; convert li_term_abs_le ρ.2 one_le_two hw2 n using 1; ring

theorem li_criterion_mp : RiemannHypothesis → ∀ n > 0, 0 < RiemannHypothesis.lambda n := by
  intro hRH n hn
  have hre (ρ : NPZ) : ρ.1.re = 1 / 2 :=
    hRH ρ.1 ρ.2.2.2.2 (fun ⟨k, hk⟩ ↦ by have := ρ.2.1; rw [hk] at this; simp at this; linarith)
      (fun h ↦ by have := ρ.2.2.1; rw [h, one_re] at this; exact lt_irrefl 1 this)
  have hnorm1 (ρ : NPZ) : ‖1 - 1 / ρ.1‖ = 1 := by
    have hρ0 : ρ.1 ≠ 0 := fun h ↦ by have := ρ.2.1; rw [h, zero_re] at this; exact lt_irrefl 0 this
    rw [show 1 - 1 / ρ.1 = (ρ.1 - 1) / ρ.1 by field_simp [hρ0], norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hρ0)]
    have hsq : ‖ρ.1 - 1‖ ^ 2 = ‖ρ.1‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp only [sub_re, sub_im, one_re, one_im, sub_zero]; linarith [hre ρ]
    nlinarith [norm_nonneg (ρ.1 - 1), norm_nonneg ρ.1]
  have hterm_eq (ρ : NPZ) : 2 * (1 - (1 - 1 / ρ.1) ^ n).re = ‖1 - (1 - 1 / ρ.1) ^ n‖ ^ 2 := by
    have h1 : ‖(1 - 1 / ρ.1) ^ n‖ ^ 2 = 1 := by rw [norm_pow, hnorm1 ρ, one_pow, one_pow]
    rw [← normSq_eq_norm_sq, normSq_apply]; simp only [sub_re, sub_im, one_re, one_im, zero_sub, neg_mul, mul_neg, neg_neg]
    rw [← normSq_eq_norm_sq, normSq_apply, ← sq, ← sq] at h1; nlinarith
  have hex : ∃ ρ : NPZ, (1 - 1 / ρ.1) ^ n ≠ 1 := by
    by_contra hall; push Not at hall
    have hne : (Polynomial.X ^ n - 1 : Polynomial ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg (fun p ↦ p.coeff n) h0; simp [Polynomial.coeff_one, hn.ne'] at this
    have hfin_roots : {z : ℂ | z ^ n = 1}.Finite :=
      (Polynomial.roots (Polynomial.X ^ n - 1 : Polynomial ℂ)).toFinset.finite_toSet.subset fun z hz ↦ by
        simp only [mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]; exact sub_eq_zero.mpr hz
    have hinj : Function.Injective (fun ρ : NPZ ↦ (1 - 1 / ρ.1 : ℂ)) := fun ρ₁ ρ₂ h ↦ by
      have h1 : 1 / ρ₁.1 = 1 / ρ₂.1 := by linear_combination -h
      have hne1 : ρ₁.1 ≠ 0 := fun h0 ↦ by have := ρ₁.2.1; rw [h0, zero_re] at this; exact lt_irrefl 0 this
      have hne2 : ρ₂.1 ≠ 0 := fun h0 ↦ by have := ρ₂.2.1; rw [h0, zero_re] at this; exact lt_irrefl 0 this
      exact Subtype.ext (by field_simp [hne1, hne2] at h1; exact h1.symm)
    have : Infinite NPZ := infinite_coe_iff.mpr nontrivialPosZeros_infinite
    exact (infinite_range_of_injective hinj) (hfin_roots.subset (by rintro _ ⟨ρ, rfl⟩; exact hall ρ))
  obtain ⟨ρ₀, hρ₀⟩ := hex
  exact lt_of_lt_of_le (by rw [hterm_eq ρ₀]; exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hρ₀.symm)) 2)
    ((summable_li_term n).le_tsum ρ₀ fun ρ _ ↦ by rw [hterm_eq ρ]; exact sq_nonneg _)

/- Section 5: Backward direction via Dirichlet pigeonhole and full `li_criterion` -/

lemma exists_bad_zero (h : ¬ RiemannHypothesis) : ∃ ρ : NPZ, 1 < ‖1 - 1 / ρ.1‖ := by
  unfold RiemannHypothesis at h; push Not at h
  obtain ⟨s, hζ, hnt, hs1, hne_half⟩ := h
  have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, riemannZeta_zero] at hζ; norm_num at hζ
  have hre1 : s.re < 1 := lt_of_not_ge fun hge ↦ riemannZeta_ne_zero_of_one_le_re hge hζ
  have hre0 : 0 < s.re := by
    by_contra hle; push Not at hle
    have hΛ : completedRiemannZeta s ≠ 0 := fun h0 ↦ riemannZeta_ne_zero_of_one_le_re (by simp; linarith : 1 ≤ (1 - s).re)
      (by rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hs1.symm), completedRiemannZeta_one_sub, h0, zero_div])
    rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hζ
    obtain ⟨m, hm⟩ := Gammaℝ_eq_zero_iff.mp (hζ.resolve_left hΛ)
    cases m with
    | zero => simp at hm; exact hs0 hm
    | succ k => exact hnt k (by rw [hm]; push_cast; ring)
  have him : s.im ≠ 0 := fun hi ↦ riemannZeta_ne_zero_of_Ioo hre0 hre1 (by rwa [show (s.re : ℂ) = s from Complex.ext rfl (by simp [hi])])
  obtain ⟨z, hz, hzne⟩ : ∃ z ∈ NPZ, z.re ≠ 1 / 2 := by
    rcases lt_or_gt_of_ne him with hlt | hgt
    · exact ⟨conj s, ⟨by simp [hre0], by simp [hre1], by simp [hlt], by rw [riemannZeta_conj, hζ, map_zero]⟩, by simpa [one_div] using hne_half⟩
    · exact ⟨s, ⟨hre0, hre1, hgt, hζ⟩, hne_half⟩
  obtain ⟨ρ, hρ, hρlt⟩ : ∃ ρ ∈ NPZ, ρ.re < 1 / 2 := by
    rcases lt_or_gt_of_ne hzne with hlt | hgt
    · exact ⟨z, hz, hlt⟩
    · exact ⟨1 - conj z, one_sub_conj_mem_NPZ hz, by simp; linarith⟩
  refine ⟨⟨ρ, hρ⟩, ?_⟩
  have hρ0 : ρ ≠ 0 := fun h0 ↦ by have := hρ.1; rw [h0, zero_re] at this; exact lt_irrefl 0 this
  rw [show 1 - 1 / ρ = (ρ - 1) / ρ by field_simp [hρ0], norm_div, one_lt_div (norm_pos_iff.mpr hρ0)]
  have hsq : ‖ρ‖ ^ 2 < ‖ρ - 1‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im, sub_zero]; linarith
  nlinarith [norm_nonneg ρ, norm_nonneg (ρ - 1)]

lemma dirichlet_phases {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℂ) (N₀ : ℕ) :
    ∃ n ≥ N₀, ∀ i, ‖a i‖ ^ n / 2 ≤ ((a i) ^ n).re := by
  let θ : ι → ℝ := fun i ↦ (a i).arg / (2 * π)
  let f : Fin (6 ^ Fintype.card ι + 1) → (ι → Fin 6) := fun k i ↦
    ⟨⌊6 * Int.fract (((k : ℕ) * N₀ : ℕ) * θ i)⌋₊, (Nat.floor_lt (mul_nonneg (by norm_num) (Int.fract_nonneg _))).mpr
      (by have := Int.fract_lt_one (((k : ℕ) * N₀ : ℕ) * θ i); push_cast at this ⊢; linarith)⟩
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hlt : (k₁ : ℕ) < (k₂ : ℕ) generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hne (Fin.ext h.symm)))
  let d : ℕ := (k₂ : ℕ) - (k₁ : ℕ)
  refine ⟨d * N₀, Nat.le_mul_of_pos_left N₀ (by omega), fun i ↦ ?_⟩
  let x₁ : ℝ := ((k₁ : ℕ) * N₀ : ℕ) * θ i; let x₂ : ℝ := ((k₂ : ℕ) * N₀ : ℕ) * θ i
  have hbox : ⌊6 * Int.fract x₁⌋₊ = ⌊6 * Int.fract x₂⌋₊ := congrArg Fin.val (congrFun heq i)
  have hdiff : |Int.fract x₂ - Int.fract x₁| < 1 / 6 := by
    have h1 := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (Int.fract_nonneg x₁))
    have h2 := Nat.lt_floor_add_one (6 * Int.fract x₁)
    have h3 := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (Int.fract_nonneg x₂))
    have h4 := Nat.lt_floor_add_one (6 * Int.fract x₂)
    rw [hbox] at h1 h2; rw [abs_lt]; constructor <;> linarith
  let m : ℤ := ⌊x₂⌋ - ⌊x₁⌋; let δ : ℝ := Int.fract x₂ - Int.fract x₁
  have hangle : ((d * N₀ : ℕ) : ℝ) * (a i).arg = 2 * π * δ + (m : ℝ) * (2 * π) := by
    have hfract : ((d * N₀ : ℕ) : ℝ) * θ i = δ + m := by
      rw [show ((d * N₀ : ℕ) : ℝ) = ((k₂ : ℕ) * N₀ : ℕ) - ((k₁ : ℕ) * N₀ : ℕ) by
        dsimp [d]; rw [Nat.sub_mul, Nat.cast_sub (Nat.mul_le_mul_right N₀ hlt.le)], sub_mul]
      dsimp only [δ, m, x₁, x₂]; rw [Int.fract, Int.fract]; push_cast; ring
    rw [show (a i).arg = 2 * π * θ i by dsimp [θ]; field_simp [pi_ne_zero]]; linear_combination 2 * π * hfract
  have hpow_re : ((a i) ^ (d * N₀)).re = ‖a i‖ ^ (d * N₀) * Real.cos (((d * N₀ : ℕ) : ℝ) * (a i).arg) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (a i)]
    rw [mul_pow, ← Complex.exp_nat_mul, ← ofReal_pow,
      show ((d * N₀ : ℕ) : ℂ) * ((a i).arg * I) = (((d * N₀ : ℕ) : ℝ) * (a i).arg : ℝ) * I by push_cast; ring,
      exp_mul_I, ← ofReal_cos, ← ofReal_sin, re_ofReal_mul, add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hcos : (1 / 2 : ℝ) ≤ Real.cos (((d * N₀ : ℕ) : ℝ) * (a i).arg) := by
    rw [hangle, Real.cos_add_int_mul_two_pi, ← Real.cos_abs, ← cos_pi_div_three]
    have hδ : |2 * π * δ| ≤ π / 3 := by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]; nlinarith [pi_pos, hdiff]
    exact antitoneOn_cos ⟨abs_nonneg _, hδ.trans (by linarith [pi_pos])⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hδ
  rw [hpow_re]; nlinarith [pow_nonneg (norm_nonneg (a i)) (d * N₀)]

theorem li_criterion : RiemannHypothesis ↔ ∀ n > 0, 0 < RiemannHypothesis.lambda n := by
  refine ⟨li_criterion_mp, fun hpos ↦ ?_⟩
  classical
  by_contra hnotRH
  obtain ⟨ρ₀, hr1⟩ := exists_bad_zero hnotRH
  let w (ρ : NPZ) : ℂ := 1 - 1 / ρ.1
  let r : ℝ := ‖w ρ₀‖; let b : ℝ := (1 + r) / 2
  have hb1 : 1 < b := by dsimp [b, r]; linarith
  have hbr : b < r := by dsimp [b, r]; linarith
  have hSfin : {ρ : NPZ | b ≤ ‖w ρ‖}.Finite := by
    have hsub : Subtype.val '' {ρ : NPZ | b ≤ ‖w ρ‖} ⊆ closedBall (0 : ℂ) (1 / (b - 1)) ∩ riemannZetaZeros := by
      rintro _ ⟨ρ, hρ, rfl⟩
      refine ⟨mem_closedBall_zero_iff.mpr ?_, ρ.2.2.2.2⟩
      have hρ0 : 0 < ‖ρ.1‖ := norm_pos_iff.mpr fun h0 ↦ by have := ρ.2.1; rw [h0, zero_re] at this; exact lt_irrefl 0 this
      have h1 : b - 1 ≤ 1 / ‖ρ.1‖ := by linarith [(show b ≤ ‖1 - 1 / ρ.1‖ from hρ).trans ((norm_sub_le _ _).trans (by rw [norm_one, norm_div, norm_one]))]
      rw [le_div_iff₀ (by linarith : 0 < b - 1)]; linarith [(le_div_iff₀ hρ0).mp h1]
    exact ((isCompact_closedBall (0 : ℂ) (1 / (b - 1))).inter_riemannZetaZeros_finite.subset hsub).of_finite_image Subtype.val_injective.injOn
  let S := hSfin.toFinset
  have hmem (ρ : NPZ) : ρ ∈ S ↔ b ≤ ‖w ρ‖ := hSfin.mem_toFinset
  have hρ₀S : ρ₀ ∈ S := (hmem ρ₀).mpr hbr.le
  let G : ℝ := ∑' ρ : NPZ, 1 / ‖ρ.1‖ ^ 2
  have hdom : ∀ᶠ n : ℕ in atTop, 2 * (S.card : ℝ) + 2 * ((n : ℝ) + (n : ℝ) ^ 2 * b ^ n) * G < r ^ n := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * (S.card : ℝ) * (1 / r ^ n) + 2 * ((n : ℝ) / r ^ n + (n : ℝ) ^ 2 / (r / b) ^ n) * G) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_const_div_const_pow_of_one_lt 0 (hb1.trans hbr)).const_mul (2 * (S.card : ℝ))).add
        ((((tendsto_pow_const_div_const_pow_of_one_lt 1 (hb1.trans hbr)).add
          (tendsto_pow_const_div_const_pow_of_one_lt 2 ((one_lt_div (by linarith)).mpr hbr))).const_mul 2).mul_const G)
    filter_upwards [hlim.eventually_lt_const zero_lt_one] with n hn
    have hrn : (0 : ℝ) < r ^ n := pow_pos (by linarith) n
    have hbn : (0 : ℝ) < b ^ n := pow_pos (by linarith) n
    rw [show 2 * (S.card : ℝ) + 2 * ((n : ℝ) + (n : ℝ) ^ 2 * b ^ n) * G =
      (2 * (S.card : ℝ) * (1 / r ^ n) + 2 * ((n : ℝ) / r ^ n + (n : ℝ) ^ 2 / (r / b) ^ n) * G) * r ^ n by
        clear_value b r; rw [div_pow, div_div_eq_mul_div]; field_simp [hrn.ne', hbn.ne']]
    simpa using mul_lt_mul_of_pos_right hn hrn
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hdom
  obtain ⟨n, hnN, hphase⟩ := dirichlet_phases (fun i : S ↦ w i.1) (max N₀ 1)
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hnN)
  have hdom_n := hN₀ n (le_trans (le_max_left _ _) hnN)
  let B : ℝ := 2 * ((n : ℝ) + (n : ℝ) ^ 2 * b ^ n)
  let u (ρ : NPZ) : ℝ := (if ρ ∈ S then 2 else 0) - (if ρ = ρ₀ then r ^ n else 0) + B * (1 / ‖ρ.1‖ ^ 2)
  have hs1 : Summable fun ρ : NPZ ↦ if ρ ∈ S then (2 : ℝ) else 0 := summable_of_ne_finset_zero (s := S) fun _ hρ ↦ by simp [hρ]
  have hs2 : Summable fun ρ : NPZ ↦ if ρ = ρ₀ then r ^ n else 0 := summable_of_ne_finset_zero (s := {ρ₀}) fun _ hρ ↦ by simp at hρ; simp [hρ]
  have hbnd (ρ : NPZ) : 2 * (1 - (w ρ) ^ n).re ≤ u ρ := by
    have hnn : 0 ≤ B * (1 / ‖ρ.1‖ ^ 2) := mul_nonneg (by dsimp [B]; positivity) (by positivity)
    by_cases hS : ρ ∈ S
    · have hp := hphase ⟨ρ, hS⟩
      by_cases he : ρ = ρ₀
      · subst he; simp only [u, hρ₀S, if_true, sub_re, one_re]; dsimp [r] at *; linarith
      · simp only [u, hS, if_true, he, if_false, sub_zero, sub_re, one_re]; linarith [pow_nonneg (norm_nonneg (w ρ)) n]
    · have hne : ρ ≠ ρ₀ := fun he ↦ hS (he ▸ hρ₀S)
      simp only [u, hS, hne, if_false, sub_zero, zero_add]
      exact (le_abs_self _).trans ((li_term_abs_le ρ.2 hb1.le (le_of_not_ge fun h ↦ hS ((hmem ρ).mpr h)) n).trans_eq (by dsimp [B]; ring))
  have hle : RiemannHypothesis.lambda n ≤ ∑' ρ, u ρ := (summable_li_term n).tsum_le_tsum hbnd ((hs1.sub hs2).add (summable_inv_norm_sq.mul_left B))
  have hu_val : ∑' ρ, u ρ = 2 * (S.card : ℝ) - r ^ n + B * G := by
    dsimp [u]
    rw [(hs1.sub hs2).tsum_add (summable_inv_norm_sq.mul_left B), hs1.tsum_sub hs2, tsum_mul_left,
      tsum_eq_sum (s := S) (fun _ hρ ↦ by simp [hρ]), tsum_ite_eq]; simp [G, mul_comm]
  linarith [hpos n hn_pos]

end OMA_Li


theorem OMA.solution : OMA.R_RiemannHypothesis_li_criterion_R1.H1 :=
  OMA_Li.li_criterion_mp
