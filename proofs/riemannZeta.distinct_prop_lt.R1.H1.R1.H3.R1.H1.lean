import OMAReductions.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H3_R1
import Mathlib

/-!
Ultra-compact 2-for-1 proof of the Weil Explicit Formula for `riemannZeta` (Alpöge–Furman
frequency-space density `ν_X = μ + Π_X + P_X` and Montgomery–Taylor window Gram identity).
-/

namespace OMA_RZExplicit

open Real MeasureTheory Complex Filter Topology Set Metric
open scoped BigOperators ArithmeticFunction CompactlySupported ComplexConjugate ContDiff Convolution FourierTransform

noncomputable section

/- Section 1: Bilateral Laplace Transform `M` and Fourier Inversion -/

def M (k : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ u : ℝ, k u * cexp ((s - 1 / 2) * (u : ℂ))

lemma M_refl (k : ℝ → ℂ) (s : ℂ) :
    M k (1 - s) = M (fun u => k (-u)) s := by
  unfold M
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [ofReal_neg]
  congr 2; ring

lemma integrable_M_integrand {k : ℝ → ℂ} (hk : Continuous k) (hsupp : HasCompactSupport k) (s : ℂ) :
    Integrable (fun u : ℝ => k u * cexp ((s - 1 / 2) * (u : ℂ))) :=
  (hk.mul (by fun_prop)).integrable_of_hasCompactSupport hsupp.mul_right

lemma differentiable_M {k : ℝ → ℂ} (hk : Continuous k) (hsupp : HasCompactSupport k) :
    Differentiable ℂ (M k) := fun s₀ => by
  let bound : ℝ → ℝ := fun u => ‖k u‖ * |u| * Real.exp ((‖s₀‖ + 2) * |u|)
  have hbound_int : Integrable bound :=
    ((hk.norm.mul continuous_abs).mul (by fun_prop)).integrable_of_hasCompactSupport
      ((hsupp.norm.mul_right).mul_right)
  have hderiv : HasDerivAt (M k)
      (∫ u : ℝ, k u * ((u : ℂ) * cexp ((s₀ - 1 / 2) * (u : ℂ)))) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s u => k u * cexp ((s - 1 / 2) * (u : ℂ)))
      (F' := fun s u => k u * ((u : ℂ) * cexp ((s - 1 / 2) * (u : ℂ))))
      (s := ball s₀ 1) (Metric.ball_mem_nhds s₀ zero_lt_one)
      (Eventually.of_forall fun s => (integrable_M_integrand hk hsupp s).aestronglyMeasurable)
      (integrable_M_integrand hk hsupp s₀)
      (by
        have hc : Continuous fun u : ℝ => k u * ((u : ℂ) * cexp ((s₀ - 1 / 2) * (u : ℂ))) :=
          hk.mul (continuous_ofReal.mul (by fun_prop))
        exact hc.aestronglyMeasurable)
      ?_ hbound_int ?_).2
    · refine Eventually.of_forall fun u s hs => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : ((s - 1 / 2) * (u : ℂ)).re ≤ (‖s₀‖ + 2) * |u| := by
        have hs1 : ‖s - 1 / 2‖ ≤ ‖s₀‖ + 2 := by
          have hd : ‖s - s₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hs
          have htri : ‖s - 1 / 2‖ ≤ ‖s - s₀‖ + ‖s₀‖ + ‖(1 / 2 : ℂ)‖ := by
            calc ‖s - 1 / 2‖ = ‖(s - s₀) + s₀ - 1 / 2‖ := by ring_nf
              _ ≤ ‖(s - s₀) + s₀‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
              _ ≤ ‖s - s₀‖ + ‖s₀‖ + ‖(1 / 2 : ℂ)‖ := add_le_add (norm_add_le _ _) le_rfl
          have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          linarith
        calc ((s - 1 / 2) * (u : ℂ)).re ≤ ‖(s - 1 / 2) * (u : ℂ)‖ := re_le_norm _
          _ = ‖s - 1 / 2‖ * |u| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ (‖s₀‖ + 2) * |u| := mul_le_mul_of_nonneg_right hs1 (abs_nonneg u)
      calc ‖k u‖ * (|u| * Real.exp ((s - 1 / 2) * (u : ℂ)).re)
          = ‖k u‖ * |u| * Real.exp ((s - 1 / 2) * (u : ℂ)).re := by ring
        _ ≤ bound u := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)
    · refine Eventually.of_forall fun u s _ => ?_
      have h1 : HasDerivAt (fun z : ℂ => (z - 1 / 2) * (u : ℂ)) (u : ℂ) s := by
        simpa using ((hasDerivAt_id s).sub_const (1 / 2 : ℂ)).mul_const (u : ℂ)
      have h2 := h1.cexp.const_mul (k u)
      simpa [mul_comm, mul_left_comm, mul_assoc] using h2
  exact hderiv.differentiableAt

lemma M_deriv_eq {k : ℝ → ℂ} (hk : ContDiff ℝ 1 k) (hsupp : HasCompactSupport k) (s : ℂ) :
    M (deriv k) s = -(s - 1 / 2) * M k s := by
  have hcont_k : Continuous k := hk.continuous
  have hcont_dk : Continuous (deriv k) := hk.continuous_deriv le_rfl
  have hsupp_dk : HasCompactSupport (deriv k) := hsupp.deriv
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hF_deriv : ∀ u : ℝ, HasDerivAt (fun x : ℝ => k x * cexp ((s - 1 / 2) * (x : ℂ)))
      (deriv k u * cexp ((s - 1 / 2) * (u : ℂ)) +
        (s - 1 / 2) * (k u * cexp ((s - 1 / 2) * (u : ℂ)))) u := fun u => by
    have h1 : HasDerivAt k (deriv k u) u := (hk.differentiable (by norm_num) u).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => cexp ((s - 1 / 2) * (x : ℂ)))
        (cexp ((s - 1 / 2) * (u : ℂ)) * (s - 1 / 2)) u := by
      have ha : HasDerivAt (fun x : ℝ => (s - 1 / 2) * (x : ℂ)) (s - 1 / 2) u := by
        simpa using (ofRealCLM.hasDerivAt (x := u)).const_mul (s - 1 / 2)
      exact ha.cexp
    have h12 := h1.mul h2
    rwa [show deriv k u * cexp ((s - 1 / 2) * (u : ℂ)) + k u * (cexp ((s - 1 / 2) * (u : ℂ)) * (s - 1 / 2)) =
      deriv k u * cexp ((s - 1 / 2) * (u : ℂ)) + (s - 1 / 2) * (k u * cexp ((s - 1 / 2) * (u : ℂ))) by ring] at h12
  have h1_int := integrable_M_integrand hcont_dk hsupp_dk s
  have h2_int := (integrable_M_integrand hcont_k hsupp s).const_mul (s - 1 / 2)
  have hzero : ∫ u : ℝ, (deriv k u * cexp ((s - 1 / 2) * (u : ℂ)) +
      (s - 1 / 2) * (k u * cexp ((s - 1 / 2) * (u : ℂ)))) = 0 := by
    have ht_top : Tendsto (fun x : ℝ => k x * cexp ((s - 1 / 2) * (x : ℂ))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop R] with x hx
        have hkx : k x = 0 := by
          by_contra hne
          have hm := hR (subset_tsupport k (Function.mem_support.mpr hne))
          rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
          linarith [le_abs_self x]
        simp [hkx])
    have ht_bot : Tendsto (fun x : ℝ => k x * cexp ((s - 1 / 2) * (x : ℂ))) atBot (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_lt_atBot (-R)] with x hx
        have hkx : k x = 0 := by
          by_contra hne
          have hm := hR (subset_tsupport k (Function.mem_support.mpr hne))
          rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
          linarith [neg_le_abs x]
        simp [hkx])
    simpa using integral_of_hasDerivAt_of_tendsto hF_deriv (h1_int.add h2_int) ht_bot ht_top
  rw [integral_add h1_int h2_int, integral_const_mul] at hzero
  unfold M
  linear_combination hzero

lemma M_strip_bound_const {k : ℝ → ℂ} (hk : Continuous k) (hsupp : HasCompactSupport k)
    (a b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖M k s‖ ≤ C := by
  let g : ℝ → ℝ := fun u => ‖k u‖ * (Real.exp ((a - 1 / 2) * u) + Real.exp ((b - 1 / 2) * u))
  have hg_int : Integrable g :=
    (hk.norm.mul ((by fun_prop : Continuous fun u : ℝ => Real.exp ((a - 1 / 2) * u)).add
      (by fun_prop))).integrable_of_hasCompactSupport hsupp.norm.mul_right
  have hg_nn : 0 ≤ ∫ u : ℝ, g u := integral_nonneg fun u => by dsimp [g]; positivity
  refine ⟨(∫ u : ℝ, g u) + 1, by linarith, fun s hsa hsb => ?_⟩
  calc ‖M k s‖ ≤ ∫ u : ℝ, ‖k u * cexp ((s - 1 / 2) * (u : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, g u := by
        refine integral_mono (integrable_M_integrand hk hsupp s).norm hg_int fun u => ?_
        rw [norm_mul, Complex.norm_exp]
        have hre : ((s - 1 / 2) * (u : ℂ)).re = (s.re - 1 / 2) * u := by simp
        rw [hre]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rcases le_or_gt 0 u with hu | hu
        · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith))
        · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
    _ ≤ (∫ u : ℝ, g u) + 1 := by linarith

lemma contDiff_deriv_of_succ {k : ℝ → ℂ} {m : ℕ} (hk : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) k) :
    ContDiff ℝ (m : WithTop ℕ∞) (deriv k) := by
  have h1 : ContDiff ℝ ((m : ℕ∞) + 1 : WithTop ℕ∞) k := by exact_mod_cast hk
  exact (contDiff_succ_iff_deriv.mp h1).2.2

lemma hasCompactSupport_iteratedDeriv {k : ℝ → ℂ} (hsupp : HasCompactSupport k) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n k) := by
  induction n generalizing k with
  | zero => simpa using hsupp
  | succ m ih => rw [iteratedDeriv_succ']; exact ih hsupp.deriv

lemma M_iteratedDeriv_eq {k : ℝ → ℂ} {n : ℕ} (hk : ContDiff ℝ n k)
    (hsupp : HasCompactSupport k) (s : ℂ) :
    M (iteratedDeriv n k) s = (-(s - 1 / 2)) ^ n * M k s := by
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    have hk1 : ContDiff ℝ 1 k := hk.of_le (by exact_mod_cast Nat.succ_pos m)
    have hdk : ContDiff ℝ m (deriv k) := contDiff_deriv_of_succ hk
    rw [iteratedDeriv_succ', ih hdk hsupp.deriv, M_deriv_eq hk1 hsupp s, pow_succ']
    ring

lemma M_strip_decay {k : ℝ → ℂ} {n : ℕ} (hk : ContDiff ℝ n k) (hsupp : HasCompactSupport k)
    (a b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖M k s‖ ≤ C / (1 + |s.im|) ^ n := by
  obtain ⟨C0, hC0, h0⟩ := M_strip_bound_const hk.continuous hsupp a b
  have hdn_cont : Continuous (iteratedDeriv n k) := hk.continuous_iteratedDeriv n le_rfl
  obtain ⟨Cn, hCn, hn⟩ := M_strip_bound_const hdn_cont (hasCompactSupport_iteratedDeriv hsupp n) a b
  refine ⟨2 ^ n * (C0 + Cn), by positivity, fun s hsa hsb => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  by_cases him : |s.im| ≤ 1
  · calc ‖M k s‖ * (1 + |s.im|) ^ n
        ≤ C0 * 2 ^ n := mul_le_mul (h0 s hsa hsb) (pow_le_pow_left₀ (by positivity) (by linarith) n)
          (by positivity) hC0.le
      _ ≤ 2 ^ n * (C0 + Cn) := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  · push Not at him
    have hnorm_ge : |s.im| ≤ ‖-(s - 1 / 2)‖ := by
      rw [norm_neg]
      have := abs_im_le_norm (s - 1 / 2)
      simpa using this
    have h1le : 1 + |s.im| ≤ 2 * ‖-(s - 1 / 2)‖ := by linarith
    have hpow := pow_le_pow_left₀ (by positivity) h1le n
    rw [mul_pow] at hpow
    have hmul : ‖-(s - 1 / 2)‖ ^ n * ‖M k s‖ ≤ Cn := by
      rw [← norm_pow, ← norm_mul, ← M_iteratedDeriv_eq hk hsupp s]
      exact hn s hsa hsb
    calc ‖M k s‖ * (1 + |s.im|) ^ n
        ≤ ‖M k s‖ * (2 ^ n * ‖-(s - 1 / 2)‖ ^ n) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ n * (‖-(s - 1 / 2)‖ ^ n * ‖M k s‖) := by ring
      _ ≤ 2 ^ n * Cn := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ ≤ 2 ^ n * (C0 + Cn) := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]

lemma fourier_eq_M (k : ℝ → ℂ) (ξ : ℝ) :
    𝓕 k ξ = M k (1 / 2 + ((-2 * π * ξ : ℝ) : ℂ) * I) := by
  rw [Real.fourier_eq', M]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, RCLike.inner_apply]
  congr 2; simp only [conj_trivial]; push_cast; ring

lemma fourier_inv_M {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hsupp : HasCompactSupport k) (σ x : ℝ) :
    (1 / (2 * π : ℂ)) * ∫ t : ℝ, M k ((σ : ℂ) + (t : ℂ) * I) *
      cexp (-((((σ : ℂ) + (t : ℂ) * I) - 1 / 2) * (x : ℂ))) = k x := by
  let g : ℝ → ℂ := fun u => k u * cexp (((σ : ℂ) - 1 / 2) * (u : ℂ))
  have hg2 : ContDiff ℝ 2 g := hk.mul (Complex.contDiff_exp.comp
    (contDiff_const.mul ofRealCLM.contDiff))
  have hgsupp : HasCompactSupport g := hsupp.mul_right
  have hg_int : Integrable g := hg2.continuous.integrable_of_hasCompactSupport hgsupp
  have hMg : ∀ t : ℝ, M k ((σ : ℂ) + (t : ℂ) * I) = M g (1 / 2 + (t : ℂ) * I) := fun t => by
    unfold M g
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hFg_int : Integrable (𝓕 g) := by
    obtain ⟨C, hC, hdec⟩ := M_strip_decay hg2 hgsupp (1 / 2) (1 / 2)
    have hbase : Integrable (fun ξ : ℝ => C / (1 + |(-2 * π * ξ)|) ^ 2) := by
      have h1 : Integrable (fun y : ℝ => (1 + y ^ 2)⁻¹) := integrable_inv_one_add_sq
      have hcont : Continuous (fun y : ℝ => C / (1 + |y|) ^ 2) :=
        continuous_const.div (by fun_prop) fun y => by positivity
      have h2 : Integrable (fun y : ℝ => C / (1 + |y|) ^ 2) :=
        (h1.const_mul (2 * C)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hinv : ((1 + |y|) ^ 2)⁻¹ ≤ 2 * (1 + y ^ 2)⁻¹ := by
            rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_abs y, abs_nonneg y]
          calc C / (1 + |y|) ^ 2 = C * ((1 + |y|) ^ 2)⁻¹ := div_eq_mul_inv _ _
            _ ≤ C * (2 * (1 + y ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv hC.le
            _ = 2 * C * (1 + y ^ 2)⁻¹ := by ring)
      simpa using h2.comp_mul_left' (show (-2 * π : ℝ) ≠ 0 by linarith [pi_pos])
    have hmeas : AEStronglyMeasurable (𝓕 g) volume :=
      (((differentiable_M hg2.continuous hgsupp).continuous.comp
        (by fun_prop : Continuous fun ξ : ℝ => (1 / 2 : ℂ) + ((-2 * π * ξ : ℝ) : ℂ) * I)).aestronglyMeasurable).congr
        (Eventually.of_forall fun ξ => (fourier_eq_M g ξ).symm)
    refine hbase.mono' hmeas (Eventually.of_forall fun ξ => ?_)
    rw [fourier_eq_M]
    simpa using hdec (1 / 2 + ((-2 * π * ξ : ℝ) : ℂ) * I) (by simp) (by simp)
  have hinv := congrFun (hg2.continuous.fourierInv_fourier_eq hg_int hFg_int) x
  rw [Real.fourierInv_eq'] at hinv
  have hsub : ∫ t : ℝ, M g (1 / 2 + (t : ℂ) * I) * cexp (-(t : ℂ) * I * (x : ℂ)) =
      (2 * π : ℂ) * ∫ ξ : ℝ, cexp (((2 * π * (ξ * x) : ℝ) : ℂ) * I) • 𝓕 g ξ := by
    have hch := Measure.integral_comp_mul_left (fun t : ℝ => M g (1 / 2 + (t : ℂ) * I) * cexp (-(t : ℂ) * I * (x : ℂ)))
      (-2 * π : ℝ)
    have habs : |-2 * π| = 2 * π := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos pi_pos]
    rw [abs_inv, habs] at hch
    have heq : (∫ ξ : ℝ, M g (1 / 2 + ((-2 * π * ξ : ℝ) : ℂ) * I) * cexp (-((-2 * π * ξ : ℝ) : ℂ) * I * (x : ℂ))) =
        ∫ ξ : ℝ, cexp (((2 * π * (ξ * x) : ℝ) : ℂ) * I) • 𝓕 g ξ := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [fourier_eq_M, smul_eq_mul, mul_comm]; congr 2; push_cast; ring
    rw [heq] at hch
    have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    have hch' : ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, M g (1 / 2 + (t : ℂ) * I) * cexp (-(t : ℂ) * I * (x : ℂ)) =
        ∫ ξ : ℝ, cexp (((2 * π * (ξ * x) : ℝ) : ℂ) * I) • 𝓕 g ξ := by
      simpa [Complex.real_smul] using hch.symm
    have hmul := congrArg ((2 * π : ℂ) * ·) hch'
    push_cast at hmul ⊢
    rwa [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast h2pi), one_mul] at hmul
  have hinv' : ∫ ξ : ℝ, cexp (((2 * π * (ξ * x) : ℝ) : ℂ) * I) • 𝓕 g ξ = g x := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ξ => ?_)) hinv
    dsimp only
    rw [RCLike.inner_apply]; simp only [conj_trivial]; congr 2; push_cast; ring
  have hfactor : ∫ t : ℝ, M k ((σ : ℂ) + (t : ℂ) * I) *
      cexp (-((((σ : ℂ) + (t : ℂ) * I) - 1 / 2) * (x : ℂ))) =
      cexp (-(((σ : ℂ) - 1 / 2) * (x : ℂ))) *
        ∫ t : ℝ, M g (1 / 2 + (t : ℂ) * I) * cexp (-(t : ℂ) * I * (x : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [hMg t]
    have hexp : cexp (-((((σ : ℂ) + (t : ℂ) * I) - 1 / 2) * (x : ℂ))) =
        cexp (-(((σ : ℂ) - 1 / 2) * (x : ℂ))) * cexp (-(t : ℂ) * I * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [hfactor, hsub, hinv']
  dsimp [g]
  have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  calc (1 / (2 * π : ℂ)) * (cexp (-(((σ : ℂ) - 1 / 2) * (x : ℂ))) *
        ((2 * π : ℂ) * (k x * cexp (((σ : ℂ) - 1 / 2) * (x : ℂ)))))
      = ((1 / (2 * π : ℂ)) * (2 * π : ℂ)) * k x *
        (cexp (-(((σ : ℂ) - 1 / 2) * (x : ℂ))) * cexp (((σ : ℂ) - 1 / 2) * (x : ℂ))) := by ring
    _ = k x := by rw [one_div_mul_cancel h2pi, one_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/- Section 2: Entire Completed Zeta `Xi` and Elementary Bounds -/

def Xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma differentiable_Xi : Differentiable ℂ Xi :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

lemma analyticOnNhd_Xi (U : Set ℂ) : AnalyticOnNhd ℂ Xi U :=
  fun z _ => differentiable_Xi.analyticAt z

lemma Xi_one_sub (s : ℂ) : Xi (1 - s) = Xi s := by
  unfold Xi; rw [completedRiemannZeta₀_one_sub]; ring

lemma Xi_zero : Xi 0 = 1 := by simp [Xi]

lemma Xi_one : Xi 1 = 1 := by simp [Xi]

lemma Xi_eq_completedZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    Xi s = s * (s - 1) * completedRiemannZeta s := by
  rw [Xi, completedRiemannZeta_eq]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, h1s]; ring

lemma Xi_eq_zeta {s : ℂ} (hre : 0 < s.re) (hs1 : s ≠ 1) :
    Xi s = s * (s - 1) * Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  rw [Xi_eq_completedZeta hs0 hs1, riemannZeta_def_of_ne_zero hs0,
    mul_assoc (s * (s - 1)), mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hre)]

lemma Xi_ne_zero_of_one_le_re {s : ℂ} (hre : 1 ≤ s.re) : Xi s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1, Xi_one]; exact one_ne_zero
  · rw [Xi_eq_zeta (by linarith) hs1]
    have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre; norm_num at hre
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
      (Gammaℝ_ne_zero_of_re_pos (by linarith))) (riemannZeta_ne_zero_of_one_le_re hre)

lemma Xi_ne_zero_of_re_le_zero {s : ℂ} (hre : s.re ≤ 0) : Xi s ≠ 0 := by
  rw [← Xi_one_sub]
  exact Xi_ne_zero_of_one_le_re (by simp; linarith)

lemma Xi_eq_zero_iff (s : ℂ) :
    Xi s = 0 ↔ 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 := by
  constructor
  · intro h0
    have hre0 : 0 < s.re := by by_contra h; exact Xi_ne_zero_of_re_le_zero (not_lt.mp h) h0
    have hre1 : s.re < 1 := by by_contra h; exact Xi_ne_zero_of_one_le_re (not_lt.mp h) h0
    have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at hre1; exact lt_irrefl 1 hre1
    have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre0; exact lt_irrefl 0 hre0
    rw [Xi_eq_zeta hre0 hs1] at h0
    have hfac : s * (s - 1) * Gammaℝ s ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (Gammaℝ_ne_zero_of_re_pos hre0)
    exact ⟨hre0, hre1, (mul_eq_zero.mp h0).resolve_left hfac⟩
  · rintro ⟨hre0, hre1, hζ⟩
    have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at hre1; exact lt_irrefl 1 hre1
    rw [Xi_eq_zeta hre0 hs1, hζ, mul_zero]

lemma analyticOrderNatAt_Xi_eq {s : ℂ} (hre0 : 0 < s.re) (hre1 : s.re < 1) :
    analyticOrderNatAt Xi s = analyticOrderNatAt riemannZeta s := by
  have hU : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hsU : s ∈ {z : ℂ | 0 < z.re ∧ z.re < 1} := ⟨hre0, hre1⟩
  have heq : Xi =ᶠ[𝓝 s] fun z => (z * (z - 1) * Gammaℝ z) * riemannZeta z := by
    filter_upwards [hU.mem_nhds hsU] with z hz
    exact Xi_eq_zeta hz.1 (fun h => by rw [h, one_re] at hz; exact lt_irrefl 1 hz.2)
  have hfac_an : AnalyticAt ℂ (fun z : ℂ => z * (z - 1) * Gammaℝ z) s := by
    have hG : DifferentiableOn ℂ Gammaℝ {z : ℂ | 0 < z.re} := fun z hz => by
      have hz' : 0 < z.re := hz
      have h1 : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ (-w / 2)) z :=
        ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl (ofReal_ne_zero.mpr pi_ne_zero)))
      have h2 : DifferentiableAt ℂ (fun w : ℂ => Gamma (w / 2)) z :=
        (Complex.differentiableAt_Gamma _ fun m => by
          intro hm; have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).comp z
          (differentiableAt_id.div_const 2)
      exact (h1.mul h2).differentiableWithinAt
    have hG_an : AnalyticAt ℂ Gammaℝ s :=
      (hG.analyticOnNhd (isOpen_lt continuous_const continuous_re)) s hre0
    exact ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul hG_an)
  have hfac_ne : s * (s - 1) * Gammaℝ s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (fun h => by rw [h, zero_re] at hre0; exact lt_irrefl 0 hre0)
      (sub_ne_zero.mpr fun h => by rw [h, one_re] at hre1; exact lt_irrefl 1 hre1))
      (Gammaℝ_ne_zero_of_re_pos hre0)
  have hζ_an : AnalyticAt ℂ riemannZeta s :=
    analyticOn_riemannZeta s (fun h => by rw [Set.mem_singleton_iff] at h; rw [h, one_re] at hre1; exact lt_irrefl 1 hre1)
  have hord := analyticOrderAt_mul hfac_an hζ_an
  rw [hfac_an.analyticOrderAt_eq_zero.mpr hfac_ne, zero_add] at hord
  exact congrArg ENat.toNat ((analyticOrderAt_congr heq).trans hord)

lemma completedZeta₀_strip_bound (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖completedRiemannZeta₀ s‖ ≤ C := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  have ha : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (((a / 2 : ℝ) : ℂ) - 1) • P.f_modif t) (Ioi 0) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin (a / 2 : ℝ)).1
  have hb : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (((b / 2 : ℝ) : ℂ) - 1) • P.f_modif t) (Ioi 0) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin (b / 2 : ℝ)).1
  let I : ℝ := ∫ t in Ioi (0 : ℝ), (t ^ (a / 2 - 1) + t ^ (b / 2 - 1)) * ‖P.f_modif t‖
  have hIa : IntegrableOn (fun t : ℝ => t ^ (a / 2 - 1) * ‖P.f_modif t‖) (Ioi 0) := by
    refine IntegrableOn.congr_fun ha.norm (fun t ht => ?_) measurableSet_Ioi
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
  have hIb : IntegrableOn (fun t : ℝ => t ^ (b / 2 - 1) * ‖P.f_modif t‖) (Ioi 0) := by
    refine IntegrableOn.congr_fun hb.norm (fun t ht => ?_) measurableSet_Ioi
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
  have hI_int : IntegrableOn (fun t : ℝ => (t ^ (a / 2 - 1) + t ^ (b / 2 - 1)) * ‖P.f_modif t‖) (Ioi 0) :=
    (hIa.add hIb).congr_fun (fun t _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (add_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _)) (norm_nonneg _)
  refine ⟨I / 2 + 1, by linarith, fun s hsa hsb => ?_⟩
  change ‖P.Λ₀ (s / 2) / 2‖ ≤ I / 2 + 1
  rw [norm_div, Complex.norm_ofNat]
  have hΛ : ‖P.Λ₀ (s / 2)‖ ≤ I := by
    change ‖∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖ ≤ I
    have hs_int : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s / 2 - 1) • P.f_modif t) (Ioi 0) :=
      (P.isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1
    calc ‖∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖
        ≤ ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖ := norm_integral_le_integral_norm _
      _ ≤ I := by
          refine setIntegral_mono_on hs_int.norm hI_int measurableSet_Ioi fun t ht => ?_
          rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
          have hre : (s / 2 - 1).re = s.re / 2 - 1 := by simp
          rw [hre]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rcases le_or_gt t 1 with ht1 | ht1
          · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)) (Real.rpow_nonneg ht.le _)
          · exact le_add_of_nonneg_of_le (Real.rpow_nonneg ht.le _) (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith))
  linarith

lemma Xi_strip_bound (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Xi s‖ ≤ C * (|s.im| + 2) ^ 2 := by
  obtain ⟨C0, hC0, h0⟩ := completedZeta₀_strip_bound a b
  let M : ℝ := max |a| |b| + 2
  refine ⟨C0 * M ^ 2 + 1, by positivity, fun s hsa hsb => ?_⟩
  have hre : |s.re| ≤ max |a| |b| := by
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|], by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  have hs_le : ‖s‖ ≤ M * (|s.im| + 2) := by
    have h1 : ‖s‖ ≤ |s.re| + |s.im| := norm_le_abs_re_add_abs_im s
    have hM1 : 1 ≤ M := by linarith [le_max_left |a| |b|, abs_nonneg a]
    nlinarith [abs_nonneg s.im]
  have hs1_le : ‖s - 1‖ ≤ M * (|s.im| + 2) := by
    have h1 : ‖s - 1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s 1
    have h2 : ‖s‖ ≤ |s.re| + |s.im| := norm_le_abs_re_add_abs_im s
    have hM2 : 2 ≤ M := by linarith [le_max_left |a| |b|, abs_nonneg a]
    nlinarith [abs_nonneg s.im]
  calc ‖Xi s‖ ≤ ‖s * (s - 1) * completedRiemannZeta₀ s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ = ‖s‖ * ‖s - 1‖ * ‖completedRiemannZeta₀ s‖ + 1 := by rw [norm_mul, norm_mul, norm_one]
    _ ≤ (M * (|s.im| + 2)) * (M * (|s.im| + 2)) * C0 + 1 := by
        gcongr; exact h0 s hsa hsb
    _ ≤ (C0 * M ^ 2 + 1) * (|s.im| + 2) ^ 2 := by
        nlinarith [abs_nonneg s.im]

lemma norm_zeta_three_ge (t : ℝ) : (1 / 2 : ℝ) ≤ ‖riemannZeta (3 + (t : ℂ) * I)‖ := by
  have hre : (1 : ℝ) < (3 + (t : ℂ) * I).re := by simp
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hnorm_term : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ (3 + (t : ℂ) * I)‖ = ((n : ℝ) + 1) ^ (-3 : ℝ) := fun n => by
    rw [norm_div, norm_one, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have hre3 : (3 + (t : ℂ) * I).re = 3 := by simp
    rw [hre3, rpow_neg (by positivity), one_div]
  have hsum_norm : Summable (fun n : ℕ => ‖1 / ((n : ℂ) + 1) ^ (3 + (t : ℂ) * I)‖) := by
    simp_rw [hnorm_term]
    have hnat : Summable (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)) :=
      summable_nat_rpow.mpr (by norm_num)
    exact (hnat.comp_injective Nat.succ_injective).congr fun n => by simp [Nat.cast_add, Nat.cast_one]
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (3 + (t : ℂ) * I)) :=
    Summable.of_norm hsum_norm
  rw [hsum.tsum_eq_zero_add]
  have h0 : 1 / (((0 : ℕ) : ℂ) + 1) ^ (3 + (t : ℂ) * I) = 1 := by simp
  rw [h0]
  have htail_le : ‖∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ (3 + (t : ℂ) * I)‖ ≤ 1 / 2 := by
    have htele : HasSum (fun n : ℕ => (1 / 2 : ℝ) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ))) (1 / 2) := by
      have h1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ))) atTop (𝓝 1) := by
        have hsum_eq : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) = 1 - 1 / (N + 1 : ℝ) := fun N => by
          induction N with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        simp_rw [hsum_eq]
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h2 := h1.const_mul (1 / 2 : ℝ)
      simp only [Finset.mul_sum, mul_one] at h2
      exact (hasSum_iff_tendsto_nat_of_nonneg (f := fun n : ℕ => (1 / 2 : ℝ) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ))) (fun n => by
        have : 1 / (n + 2 : ℝ) ≤ 1 / (n + 1 : ℝ) := one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith) (1 / 2)).mpr h2
    have hnorm_tail := hsum_norm.comp_injective Nat.succ_injective
    calc ‖∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ (3 + (t : ℂ) * I)‖
        ≤ ∑' n : ℕ, ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ (3 + (t : ℂ) * I)‖ := norm_tsum_le_tsum_norm hnorm_tail
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) := by
          refine hnorm_tail.tsum_le_tsum (fun n => ?_) htele.summable
          rw [hnorm_term (n + 1)]
          have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
          rw [hcast, rpow_neg hpos.le, ← one_div,
            show ((n : ℝ) + 2) ^ (3 : ℝ) = ((n : ℝ) + 2) ^ (3 : ℕ) by simp]
          have hdiff : (1 / 2 : ℝ) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) = 1 / (2 * (n + 1 : ℝ) * (n + 2 : ℝ)) := by
            field_simp; ring
          rw [hdiff]
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith [sq_nonneg (n : ℝ)]
      _ = 1 / 2 := htele.tsum_eq
  have hrev := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ (3 + (t : ℂ) * I)))
  rw [sub_neg_eq_add, norm_one, norm_neg] at hrev
  linarith

lemma norm_Gamma_three_halves_ge (y : ℝ) :
    √π / 2 * Real.exp (-π * |y| / 2) ≤ ‖Complex.Gamma (3 / 2 + (y : ℂ) * I)‖ := by
  have h1 : ‖Complex.Gamma (1 / 2 + (y : ℂ) * I)‖ ^ 2 = π / Real.cosh (π * y) := by
    have href := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + (y : ℂ) * I)
    have hconj : 1 - (1 / 2 + (y : ℂ) * I) = conj (1 / 2 + (y : ℂ) * I) := by
      apply Complex.ext
      · simp; norm_num
      · simp
    rw [hconj, Complex.Gamma_conj, Complex.mul_conj] at href
    have hsin : Complex.sin (π * (1 / 2 + (y : ℂ) * I)) = (Real.cosh (π * y) : ℂ) := by
      rw [mul_add,
        show (π : ℂ) * (1 / 2) + (π : ℂ) * ((y : ℂ) * I) = (π * y : ℝ) * I + π / 2 by push_cast; ring,
        Complex.sin_add_pi_div_two, Complex.cos_mul_I, ofReal_cosh]
    rw [hsin] at href
    have hnorm := congrArg Complex.re href
    simp only [Complex.ofReal_re, Complex.div_ofReal_re, Complex.normSq_eq_norm_sq] at hnorm
    exact hnorm
  have hcosh : Real.cosh (π * y) ≤ Real.exp (π * |y|) := by
    rw [Real.cosh_eq]
    have h1' : Real.exp (π * y) ≤ Real.exp (π * |y|) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self y) pi_pos.le)
    have h2' : Real.exp (-(π * y)) ≤ Real.exp (π * |y|) := Real.exp_le_exp.mpr (by linarith [neg_le_abs y, mul_le_mul_of_nonneg_left (neg_le_abs y) pi_pos.le])
    linarith
  have hhalf : √π * Real.exp (-π * |y| / 2) ≤ ‖Complex.Gamma (1 / 2 + (y : ℂ) * I)‖ := by
    have hsq : (√π * Real.exp (-π * |y| / 2)) ^ 2 ≤ ‖Complex.Gamma (1 / 2 + (y : ℂ) * I)‖ ^ 2 := by
      rw [h1, mul_pow, Real.sq_sqrt pi_pos.le, ← Real.exp_nat_mul]
      rw [show (2 : ℕ) * (-π * |y| / 2) = -(π * |y|) by push_cast; ring, Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left pi_pos.le (Real.cosh_pos _) hcosh
    nlinarith [norm_nonneg (Complex.Gamma (1 / 2 + (y : ℂ) * I)), Real.sqrt_nonneg π, Real.exp_pos (-π * |y| / 2)]
  have hshift : Complex.Gamma (3 / 2 + (y : ℂ) * I) = (1 / 2 + (y : ℂ) * I) * Complex.Gamma (1 / 2 + (y : ℂ) * I) := by
    rw [show (3 / 2 : ℂ) + (y : ℂ) * I = (1 / 2 + (y : ℂ) * I) + 1 by ring]
    exact Complex.Gamma_add_one _ (fun h => by have := congrArg Complex.re h; simp at this)
  have hpre : (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * I‖ := by
    have := re_le_norm ((1 / 2 : ℂ) + (y : ℂ) * I); simpa using this
  rw [hshift, norm_mul]
  calc √π / 2 * Real.exp (-π * |y| / 2)
      = (1 / 2) * (√π * Real.exp (-π * |y| / 2)) := by ring
    _ ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * I‖ * ‖Complex.Gamma (1 / 2 + (y : ℂ) * I)‖ :=
        mul_le_mul hpre hhalf (by positivity) (norm_nonneg _)

lemma norm_Xi_three_ge :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ t : ℝ, c₀ * Real.exp (-π * |t| / 4) ≤ ‖Xi (3 + (t : ℂ) * I)‖ := by
  refine ⟨π ^ (-3 / 2 : ℝ) * √π / 2, by positivity, fun t => ?_⟩
  have hre : (0 : ℝ) < (3 + (t : ℂ) * I).re := by simp
  have hs1 : (3 : ℂ) + (t : ℂ) * I ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this
  rw [Xi_eq_zeta hre hs1, norm_mul, norm_mul, norm_mul, Gammaℝ_def, norm_mul]
  have h3 : (3 : ℝ) ≤ ‖(3 : ℂ) + (t : ℂ) * I‖ := by
    have := re_le_norm ((3 : ℂ) + (t : ℂ) * I); simpa using this
  have h2 : (2 : ℝ) ≤ ‖(3 : ℂ) + (t : ℂ) * I - 1‖ := by
    have := re_le_norm ((3 : ℂ) + (t : ℂ) * I - 1); simp at this; linarith
  have hpi : ‖(π : ℂ) ^ (-(3 + (t : ℂ) * I) / 2)‖ = π ^ (-3 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos pi_pos]; congr 1; simp
  have hG : √π / 2 * Real.exp (-π * |t| / 4) ≤ ‖Complex.Gamma ((3 + (t : ℂ) * I) / 2)‖ := by
    have heq : (3 + (t : ℂ) * I) / 2 = 3 / 2 + ((t / 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [heq]
    have h := norm_Gamma_three_halves_ge (t / 2)
    rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), show -π * (|t| / 2) / 2 = -π * |t| / 4 by ring] at h
  have hζ := norm_zeta_three_ge t
  rw [hpi]
  have hprod1 : (6 : ℝ) ≤ ‖(3 : ℂ) + (t : ℂ) * I‖ * ‖(3 : ℂ) + (t : ℂ) * I - 1‖ := by nlinarith
  have hprod2 : π ^ (-3 / 2 : ℝ) * (√π / 2 * Real.exp (-π * |t| / 4)) ≤
      π ^ (-3 / 2 : ℝ) * ‖Complex.Gamma ((3 + (t : ℂ) * I) / 2)‖ :=
    mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg pi_pos.le _)
  have hprod3 : 6 * (π ^ (-3 / 2 : ℝ) * (√π / 2 * Real.exp (-π * |t| / 4))) * (1 / 2) ≤
      ‖(3 : ℂ) + (t : ℂ) * I‖ * ‖(3 : ℂ) + (t : ℂ) * I - 1‖ *
        (π ^ (-3 / 2 : ℝ) * ‖Complex.Gamma ((3 + (t : ℂ) * I) / 2)‖) * ‖riemannZeta (3 + (t : ℂ) * I)‖ :=
    mul_le_mul (mul_le_mul hprod1 hprod2 (by positivity) (by positivity)) hζ (by positivity) (by positivity)
  have hval : 0 ≤ π ^ (-3 / 2 : ℝ) * √π / 2 * Real.exp (-π * |t| / 4) := by positivity
  linarith

/- Section 3: Zero-Counting, Landau `logDeriv Xi` Bound, and Good Horizontal Lines -/

lemma analyticOrderAt_Xi_ne_top (z : ℂ) : analyticOrderAt Xi z ≠ ⊤ := by
  intro htop
  have hev : Xi =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
  have hzero : EqOn Xi 0 univ :=
    (analyticOnNhd_Xi univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z) hev
  have := hzero (mem_univ 0)
  rw [Xi_zero] at this
  exact one_ne_zero this

lemma analyticOrderNatAt_Xi_eq_zero_iff (z : ℂ) :
    analyticOrderNatAt Xi z = 0 ↔ Xi z ≠ 0 := by
  have hnt := analyticOrderAt_Xi_ne_top z
  rcases ENat.ne_top_iff_exists.mp hnt with ⟨n, hn⟩
  have heq : analyticOrderNatAt Xi z = n := by unfold analyticOrderNatAt; rw [← hn]; simp
  rw [heq, ← (differentiable_Xi.analyticAt z).analyticOrderAt_eq_zero, ← hn]
  exact ⟨fun h => by subst h; rfl, fun h => by exact_mod_cast h⟩

lemma divisor_Xi_eq {U : Set ℂ} {u : ℂ} (hu : u ∈ U) :
    MeromorphicOn.divisor Xi U u = (analyticOrderNatAt Xi u : ℤ) := by
  rw [(analyticOnNhd_Xi U).meromorphicOn.divisor_apply hu, (differentiable_Xi.analyticAt u).meromorphicOrderAt_eq]
  have hnt := analyticOrderAt_Xi_ne_top u
  rcases ENat.ne_top_iff_exists.mp hnt with ⟨n, hn⟩
  unfold analyticOrderNatAt
  rw [← hn]
  simp

lemma divisor_Xi_ne_zero_iff {U : Set ℂ} {u : ℂ} :
    MeromorphicOn.divisor Xi U u ≠ 0 ↔ u ∈ U ∧ Xi u = 0 := by
  by_cases hu : u ∈ U
  · rw [divisor_Xi_eq hu, Int.natCast_ne_zero, ne_eq, analyticOrderNatAt_Xi_eq_zero_iff, not_not]
    exact ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩
  · have h0 : MeromorphicOn.divisor Xi U u = 0 := by
      by_contra hne
      exact hu ((MeromorphicOn.divisor Xi U).supportWithinDomain hne)
    simp [h0, hu]

lemma Xi_ratio_ball_bound :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, ∀ z ∈ closedBall (3 + (t : ℂ) * I) 6,
      ‖Xi z‖ / ‖Xi (3 + (t : ℂ) * I)‖ ≤ Real.exp (A₀ * (|t| + 2)) := by
  obtain ⟨C₁, hC₁, hup⟩ := Xi_strip_bound (-3) 9
  obtain ⟨c₀, hc₀, hlow⟩ := norm_Xi_three_ge
  let K : ℝ := C₁ / c₀ + 1
  have hK : 1 ≤ K := by linarith [div_pos hC₁ hc₀]
  refine ⟨Real.log K + 10, by linarith [Real.log_nonneg hK], fun t z hz => ?_⟩
  have hd : ‖z - (3 + (t : ℂ) * I)‖ ≤ 6 := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hre : |z.re - 3| ≤ 6 := by
    have := abs_re_le_norm (z - (3 + (t : ℂ) * I))
    simp at this; linarith
  have him : |z.im - t| ≤ 6 := by
    have := abs_im_le_norm (z - (3 + (t : ℂ) * I))
    simp at this; linarith
  have hre_lo : -3 ≤ z.re := by linarith [(abs_le.mp hre).1]
  have hre_hi : z.re ≤ 9 := by linarith [(abs_le.mp hre).2]
  have him_le : |z.im| + 2 ≤ 4 * (|t| + 2) := by
    have h1 : |z.im| ≤ |t| + 6 := by
      have := abs_sub_abs_le_abs_sub z.im t; linarith
    linarith [abs_nonneg t]
  have hnum : ‖Xi z‖ ≤ C₁ * (4 * (|t| + 2)) ^ 2 :=
    (hup z hre_lo hre_hi).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) him_le 2) hC₁.le)
  have hden : c₀ * Real.exp (-π * |t| / 4) ≤ ‖Xi (3 + (t : ℂ) * I)‖ := hlow t
  have hden_pos : 0 < c₀ * Real.exp (-π * |t| / 4) := by positivity
  calc ‖Xi z‖ / ‖Xi (3 + (t : ℂ) * I)‖
      ≤ (C₁ * (4 * (|t| + 2)) ^ 2) / (c₀ * Real.exp (-π * |t| / 4)) :=
        div_le_div₀ (by positivity) hnum hden_pos hden
    _ = (C₁ / c₀) * (16 * (|t| + 2) ^ 2 * Real.exp (π * |t| / 4)) := by
        rw [show -π * |t| / 4 = -(π * |t| / 4) by ring, Real.exp_neg]; field_simp; ring
    _ ≤ K * (Real.exp (4 * (|t| + 2)) * Real.exp (π * |t| / 4)) := by
        refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h1 : 4 * (|t| + 2) ≤ Real.exp (2 * (|t| + 2)) := by
          have h2 := Real.add_one_le_exp (|t| + 2)
          have hsq : 1 + 2 * (|t| + 2) + (|t| + 2) ^ 2 ≤ Real.exp (2 * (|t| + 2)) := by
            rw [show 2 * (|t| + 2) = (|t| + 2) + (|t| + 2) by ring, Real.exp_add]
            nlinarith [abs_nonneg t, Real.exp_pos (|t| + 2)]
          nlinarith [abs_nonneg t]
        have h2 : (4 * (|t| + 2)) ^ 2 ≤ (Real.exp (2 * (|t| + 2))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        rw [← Real.exp_nat_mul] at h2
        rw [show (2 : ℕ) * (2 * (|t| + 2)) = 4 * (|t| + 2) by push_cast; ring,
          show (4 * (|t| + 2)) ^ 2 = 16 * (|t| + 2) ^ 2 by ring] at h2
        exact h2
    _ = Real.exp (Real.log K + 4 * (|t| + 2) + π * |t| / 4) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp ((Real.log K + 10) * (|t| + 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hpi : π < 4 := pi_lt_four
        have hlog : 0 ≤ Real.log K := Real.log_nonneg hK
        nlinarith [abs_nonneg t]

lemma Xi_zero_count_ball :
    ∃ C_N : ℝ, 0 < C_N ∧ ∀ t : ℝ,
      (∑ᶠ u, MeromorphicOn.divisor Xi (closedBall (3 + (t : ℂ) * I) (11 / 2)) u : ℝ) ≤
        C_N * (|t| + 2) := by
  obtain ⟨A₀, hA₀, hrat⟩ := Xi_ratio_ball_bound
  have hlog_pos : 0 < Real.log ((6 : ℝ) / (11 / 2)) := Real.log_pos (by norm_num)
  refine ⟨A₀ / Real.log ((6 : ℝ) / (11 / 2)), by positivity, fun t => ?_⟩
  let c : ℂ := 3 + (t : ℂ) * I
  have hc_ne : Xi c ≠ 0 := Xi_ne_zero_of_one_le_re (by simp [c])
  let f : ℂ → ℂ := fun z => Xi z / Xi c
  have hf_an : AnalyticOnNhd ℂ f (closedBall c |6|) :=
    (analyticOnNhd_Xi _).div analyticOnNhd_const fun _ _ => hc_ne
  have hfc : f c ≠ 0 := by simp [f, hc_ne]
  have hM1 : (1 : ℝ) ≤ Real.exp (A₀ * (|t| + 2)) := Real.one_le_exp (by positivity)
  have h11 : |(11 / 2 : ℝ)| = 11 / 2 := abs_of_pos (by norm_num)
  have hdiv_eq : MeromorphicOn.divisor f (closedBall c (11 / 2)) =
      MeromorphicOn.divisor Xi (closedBall c (11 / 2)) := by
    ext u
    by_cases hu : u ∈ closedBall c (11 / 2)
    · have h1 : MeromorphicOn f (closedBall c (11 / 2)) :=
        ((analyticOnNhd_Xi _).div analyticOnNhd_const fun _ _ => hc_ne).meromorphicOn
      rw [h1.divisor_apply hu, (analyticOnNhd_Xi _).meromorphicOn.divisor_apply hu]
      have hmo : meromorphicOrderAt f u = meromorphicOrderAt Xi u := by
        have hconst : meromorphicOrderAt (fun _ : ℂ => (Xi c)⁻¹) u = 0 :=
          (analyticAt_const.meromorphicOrderAt_eq.trans (by
            rw [analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero hc_ne)]; rfl))
        have hfeq : f = (fun _ : ℂ => (Xi c)⁻¹) * Xi := by ext z; simp [f, div_eq_inv_mul]
        rw [hfeq, meromorphicOrderAt_mul (analyticAt_const.meromorphicAt)
          ((differentiable_Xi.analyticAt u).meromorphicAt), hconst, zero_add]
      rw [hmo]
    · have h1 : MeromorphicOn.divisor f (closedBall c (11 / 2)) u = 0 := by
        by_contra hne; exact hu ((MeromorphicOn.divisor f _).supportWithinDomain hne)
      have h2 : MeromorphicOn.divisor Xi (closedBall c (11 / 2)) u = 0 := by
        by_contra hne; exact hu ((MeromorphicOn.divisor Xi _).supportWithinDomain hne)
      rw [h1, h2]
  have hj := hf_an.sum_divisor_le (r := (11 / 2 : ℝ)) (R := (6 : ℝ)) (M := Real.exp (A₀ * (|t| + 2)))
    (by norm_num) (by norm_num) hM1 hfc (fun z hz => by
      have hzm : z ∈ closedBall c 6 := by
        rw [show (6 : ℝ) = |6| by norm_num]
        exact sphere_subset_closedBall hz
      simpa [f, norm_div] using hrat t z hzm)
  rw [h11, hdiv_eq] at hj
  have hfc_norm : ‖f c‖ = 1 := by simp [f, div_self hc_ne]
  rw [hfc_norm, div_one, Real.log_exp] at hj
  calc (∑ᶠ u, MeromorphicOn.divisor Xi (closedBall c (11 / 2)) u : ℝ)
      = ((∑ᶠ u, MeromorphicOn.divisor Xi (closedBall c (11 / 2)) u : ℤ) : ℝ) :=
        (map_finsum (Int.castRingHom ℝ) ((MeromorphicOn.divisor Xi _).finiteSupport (isCompact_closedBall c _))).symm
    _ ≤ A₀ * (|t| + 2) / Real.log (6 / (11 / 2)) := hj
    _ = A₀ / Real.log (6 / (11 / 2)) * (|t| + 2) := by ring

lemma exists_holomorphic_log_ball {c : ℂ} {R : ℝ} (hR : 0 < R) {h : ℂ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (ball c R))
    (hh_ne : ∀ z ∈ ball c R, h z ≠ 0) (hhc : h c = 1) :
    ∃ L : ℂ → ℂ, L c = 0 ∧ (∀ z ∈ ball c R, HasDerivAt L (logDeriv h z) z) ∧
      (∀ z ∈ ball c R, cexp (L z) = h z) := by
  have hld_diff : DifferentiableOn ℂ (logDeriv h) (ball c R) := by
    intro z hz
    have hnhd : ball c R ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    have hdh : DifferentiableAt ℂ h z := hh_diff.differentiableAt hnhd
    have hd2 : DifferentiableAt ℂ (deriv h) z :=
      (hh_diff.analyticOnNhd isOpen_ball).deriv z hz |>.differentiableAt
    exact (hd2.div hdh (hh_ne z hz)).differentiableWithinAt
  obtain ⟨L, hLc, hLderiv⟩ := (hld_diff.isExactOn_ball).with_val_at c 0
  refine ⟨L, hLc, hLderiv, fun z hz => ?_⟩
  let q : ℂ → ℂ := fun w => h w * cexp (-L w)
  have hq_hasDeriv0 : ∀ w ∈ ball c R, HasDerivAt q 0 w := fun w hw => by
    have hnhd : ball c R ∈ 𝓝 w := isOpen_ball.mem_nhds hw
    have hdh : HasDerivAt h (deriv h w) w := (hh_diff.differentiableAt hnhd).hasDerivAt
    have hdL : HasDerivAt (fun x => cexp (-L x)) (cexp (-L w) * (-logDeriv h w)) w :=
      ((hLderiv w hw).neg).cexp
    have hdq := hdh.mul hdL
    have hzero : deriv h w * cexp (-L w) + h w * (cexp (-L w) * (-logDeriv h w)) = 0 := by
      rw [logDeriv_apply]
      have hne := hh_ne w hw
      field_simp [hne]; ring
    rwa [hzero] at hdq
  have hq_eq : q z = q c :=
    (convex_ball c R).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hq_hasDeriv0 w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw, (hq_hasDeriv0 w hw).hasFDerivAt.fderiv]
        ext; simp)
      hz (mem_ball_self hR)
  have hqc : q c = 1 := by simp [q, hhc, hLc]
  rw [hqc] at hq_eq
  have hmul := congrArg (· * cexp (L z)) hq_eq
  dsimp only [q] at hmul
  rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, one_mul] at hmul
  exact hmul.symm

lemma extract_zeros_Xi_on_open {U : Set ℂ} (hU : IsOpen U)
    (hfin : (MeromorphicOn.divisor Xi U).support.Finite) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ z ∈ U, g z ≠ 0) ∧
      ∀ z ∈ U, Xi z = (∏ ρ ∈ hfin.toFinset, (z - ρ) ^ analyticOrderNatAt Xi ρ) * g z := by
  obtain ⟨g₀, hg₀_an, hg₀_ne, hg₀_eq⟩ :=
    (analyticOnNhd_Xi U).meromorphicOn.extract_zeros_poles
      (fun ⟨u, _⟩ => by
        rw [(differentiable_Xi.analyticAt u).meromorphicOrderAt_eq]
        intro htop
        exact analyticOrderAt_Xi_ne_top u (by simpa using htop))
      hfin
  refine ⟨g₀, hg₀_an, fun z hz => hg₀_ne ⟨z, hz⟩, fun z hz => ?_⟩
  let S := hfin.toFinset
  have hS_spec : ∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ U ∧ Xi ρ = 0 := fun ρ => by
    rw [Finite.mem_toFinset, Function.mem_support, divisor_Xi_ne_zero_iff]
  have hRHS_cont : ContinuousAt (fun w : ℂ => (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) * g₀ w) z :=
    (continuous_finsetProd S fun ρ _ => (continuous_id.sub continuous_const).pow _).continuousAt.mul
      (hg₀_an z hz).continuousAt
  have hev_nhds : ∀ᶠ w in 𝓝[≠] z,
      Xi w = (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) * g₀ w := by
    have hcod : {w | Xi w = ((∏ᶠ u, (· - u) ^ MeromorphicOn.divisor Xi U u) • g₀) w} ∈ Filter.codiscreteWithin U :=
      hg₀_eq
    have hmem := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hcod) z hz
    have hUmem : U ∈ 𝓝[≠] z := nhdsWithin_le_nhds (hU.mem_nhds hz)
    filter_upwards [hmem, hUmem] with w hw hwU
    rcases hw with hw | hw
    · change Xi w = _ at hw
      rw [hw, Pi.smul_apply', smul_eq_mul]
      congr 1
      have hmul_sub : Function.mulSupport (fun u => (fun x : ℂ => x - u) ^ MeromorphicOn.divisor Xi U u) ⊆ S := by
        intro u hu
        rw [Function.mem_mulSupport] at hu
        rw [Finset.mem_coe, hS_spec]
        by_contra hnot
        have h0 : MeromorphicOn.divisor Xi U u = 0 := by
          by_contra hne; exact hnot (divisor_Xi_ne_zero_iff.mp hne)
        rw [h0, zpow_zero] at hu; exact hu rfl
      rw [finprod_eq_prod_of_mulSupport_subset _ hmul_sub, Finset.prod_apply]
      refine Finset.prod_congr rfl fun ρ hρ => ?_
      simp [divisor_Xi_eq ((hS_spec ρ).mp hρ).1]
    · exact False.elim (hw hwU)
  have ht1 : Tendsto Xi (𝓝[≠] z) (𝓝 (Xi z)) :=
    differentiable_Xi.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun w => (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) * g₀ w) (𝓝[≠] z)
      (𝓝 ((∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt Xi ρ) * g₀ z)) :=
    hRHS_cont.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique ht1 (ht2.congr' (hev_nhds.mono fun _ h => h.symm))

lemma blaschke_norm_on_sphere {c ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ‖ρ - c‖ < R) (hz : z ∈ sphere c R) :
    ‖((R : ℂ) * (z - ρ)) / ((R : ℂ) ^ 2 - conj (ρ - c) * (z - c))‖ = 1 := by
  have hzc : ‖z - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
  have hzr : z ≠ ρ := fun h => by subst h; linarith
  have hw_sq : conj (z - c) * (z - c) = (R : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hzc]; push_cast; rfl
  have hden : (R : ℂ) ^ 2 - conj (ρ - c) * (z - c) = conj (z - ρ) * (z - c) := by
    rw [← hw_sq, ← sub_mul, ← map_sub]; congr 2; ring
  rw [hden, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    Complex.norm_conj, hzc, mul_comm R ‖z - ρ‖]
  exact div_self (mul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzr)) hR.ne')

lemma logDeriv_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hd : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) (hne : ∀ i ∈ s, f i z ≠ 0) :
    logDeriv (fun w => ∏ i ∈ s, f i w) z = ∑ i ∈ s, logDeriv (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logDeriv]
  | @insert a t ha ih =>
    have hprod_ne : (∏ i ∈ t, f i z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hne i (Finset.mem_insert_of_mem hi)
    have hprod_diff : DifferentiableAt ℂ (fun w => ∏ i ∈ t, f i w) z :=
      DifferentiableAt.fun_finsetProd fun i hi => hd i (Finset.mem_insert_of_mem hi)
    have heq : (fun w => ∏ i ∈ insert a t, f i w) = (fun w => f a w * ∏ i ∈ t, f i w) := by
      ext w; exact Finset.prod_insert ha
    rw [heq, logDeriv_mul z (hne a (Finset.mem_insert_self a t)) hprod_ne
      (hd a (Finset.mem_insert_self a t)) hprod_diff,
      ih (fun i hi => hd i (Finset.mem_insert_of_mem hi)) (fun i hi => hne i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

lemma Xi_logDeriv_landau :
    ∃ C_L : ℝ, 0 < C_L ∧ ∀ t : ℝ,
      ∃ S : Finset ℂ,
        (∀ ρ ∈ S, Xi ρ = 0 ∧ ρ ∈ closedBall (3 + (t : ℂ) * I) (11 / 2)) ∧
        (∀ ρ : ℂ, Xi ρ = 0 → ρ ∈ closedBall (3 + (t : ℂ) * I) (26 / 5) → ρ ∈ S) ∧
        ((∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℝ)) ≤ C_L * (|t| + 2)) ∧
        (∀ z ∈ closedBall (3 + (t : ℂ) * I) (22 / 5), Xi z ≠ 0 →
          ‖logDeriv Xi z - ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) / (z - ρ)‖ ≤ C_L * (|t| + 2)) := by
  obtain ⟨A₀, hA₀, hrat⟩ := Xi_ratio_ball_bound
  obtain ⟨C_N, hC_N, hcnt⟩ := Xi_zero_count_ball
  refine ⟨max C_N (100 * A₀ + 10 * C_N), by positivity, fun t => ?_⟩
  let c : ℂ := 3 + (t : ℂ) * I
  have hc_ne : Xi c ≠ 0 := Xi_ne_zero_of_one_le_re (by simp [c])
  have hc_pos : 0 < ‖Xi c‖ := norm_pos_iff.mpr hc_ne
  have hSfin : (MeromorphicOn.divisor Xi (closedBall c (11 / 2))).support.Finite :=
    (MeromorphicOn.divisor Xi (closedBall c (11 / 2))).finiteSupport (isCompact_closedBall c _)
  let Sall : Finset ℂ := hSfin.toFinset
  let D : Finset ℝ := (Sall.image fun ρ => ‖ρ - c‖).filter (fun d => (26 / 5 : ℝ) < d)
  let F : Finset ℝ := insert (11 / 2 : ℝ) D
  have hFne : F.Nonempty := Finset.insert_nonempty _ _
  let m : ℝ := F.min' hFne
  have hm_le : m ≤ 11 / 2 := Finset.min'_le F (11 / 2) (Finset.mem_insert_self _ _)
  have hm_gt : (26 / 5 : ℝ) < m := by
    have hmem : m ∈ F := Finset.min'_mem F hFne
    rcases Finset.mem_insert.mp hmem with h11 | hD
    · rw [h11]; norm_num
    · exact (Finset.mem_filter.mp hD).2
  let R₁ : ℝ := (26 / 5 + m) / 2
  let R₂ : ℝ := (R₁ + m) / 2
  have hR1_gt : (26 / 5 : ℝ) < R₁ := by dsimp [R₁]; linarith
  have hR1_lt_R2 : R₁ < R₂ := by dsimp [R₂, R₁]; linarith
  have hR2_lt_m : R₂ < m := by dsimp [R₂, R₁]; linarith
  have hR2_le : R₂ ≤ 11 / 2 := by dsimp [R₂, R₁]; linarith
  have hR1_pos : (0 : ℝ) < R₁ := by linarith
  have hno_ring : ∀ ρ : ℂ, Xi ρ = 0 → ρ ∈ ball c R₂ → ‖ρ - c‖ ≤ 26 / 5 := fun ρ hρ0 hρb => by
    by_contra hgt
    push Not at hgt
    have hρm : ρ ∈ closedBall c (11 / 2) := by
      have : dist ρ c < R₂ := mem_ball.mp hρb
      rw [mem_closedBall]; linarith
    have hρS : ρ ∈ Sall := by
      rw [Finite.mem_toFinset, Function.mem_support, divisor_Xi_ne_zero_iff]
      exact ⟨hρm, hρ0⟩
    have hle : m ≤ ‖ρ - c‖ :=
      Finset.min'_le F _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hρS, hgt⟩))
    have hlt : ‖ρ - c‖ < R₂ := by simpa [mem_ball, dist_eq_norm] using hρb
    linarith
  have hdiv_fin : (MeromorphicOn.divisor Xi (ball c R₂)).support.Finite := by
    refine hSfin.subset fun u hu => ?_
    rw [Function.mem_support, divisor_Xi_ne_zero_iff] at hu ⊢
    exact ⟨ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hR2_le) hu.1, hu.2⟩
  let S : Finset ℂ := hdiv_fin.toFinset
  have hS_spec : ∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ ball c R₂ ∧ Xi ρ = 0 := fun ρ => by
    rw [Finite.mem_toFinset, Function.mem_support, divisor_Xi_ne_zero_iff]
  have hS_sub_all : S ⊆ Sall := fun ρ hρ => by
    rw [hS_spec] at hρ
    rw [Finite.mem_toFinset, Function.mem_support, divisor_Xi_ne_zero_iff]
    exact ⟨ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hR2_le) hρ.1, hρ.2⟩
  have hS_norm_le : ∀ ρ ∈ S, ‖ρ - c‖ ≤ 26 / 5 := fun ρ hρ =>
    hno_ring ρ ((hS_spec ρ).mp hρ).2 ((hS_spec ρ).mp hρ).1
  have hS_cnt : ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℝ) ≤ C_N * (|t| + 2) := by
    have hsum1 : (∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℝ)) ≤
        ∑ ρ ∈ Sall, (analyticOrderNatAt Xi ρ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub_all fun _ _ _ => Nat.cast_nonneg _
    have hsum2 : (∑ ρ ∈ Sall, (analyticOrderNatAt Xi ρ : ℝ)) =
        (∑ᶠ u, MeromorphicOn.divisor Xi (closedBall c (11 / 2)) u : ℝ) := by
      have hsupp_sub : Function.support (fun u => ((MeromorphicOn.divisor Xi (closedBall c (11 / 2)) u : ℤ) : ℝ)) ⊆ Sall := by
        intro u hu
        rw [Function.mem_support, Int.cast_ne_zero] at hu
        exact hSfin.mem_toFinset.mpr (Function.mem_support.mpr hu)
      rw [finsum_eq_sum_of_support_subset _ hsupp_sub]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hρm : ρ ∈ closedBall c (11 / 2) := by
        rw [Finite.mem_toFinset, Function.mem_support, divisor_Xi_ne_zero_iff] at hρ; exact hρ.1
      rw [divisor_Xi_eq hρm]; norm_cast
    linarith [hcnt t]
  obtain ⟨g₀, hg₀_an, hg₀_ne, hg₀_eq⟩ := extract_zeros_Xi_on_open isOpen_ball hdiv_fin
  -- Define Blaschke-adjusted zero-free function g on ball c R₂' (containing closedBall c R₁)
  let Q : ℂ → ℂ := fun z => ∏ ρ ∈ S, (((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c)) / (R₁ : ℂ)) ^ analyticOrderNatAt Xi ρ
  let g : ℂ → ℂ := fun z => Q z * g₀ z
  have hden_ne : ∀ ρ ∈ S, ∀ z ∈ closedBall c R₁, (R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c) ≠ 0 := by
    intro ρ hρ z hz
    have hρle : ‖ρ - c‖ ≤ 26 / 5 := hS_norm_le ρ hρ
    have hzle : ‖z - c‖ ≤ R₁ := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hlt : ‖conj (ρ - c) * (z - c)‖ < ‖(R₁ : ℂ) ^ 2‖ := by
      rw [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR1_pos]
      nlinarith [norm_nonneg (ρ - c), norm_nonneg (z - c)]
    intro h0
    have heq : (R₁ : ℂ) ^ 2 = conj (ρ - c) * (z - c) := sub_eq_zero.mp h0
    rw [heq] at hlt; exact lt_irrefl _ hlt
  have hQ_ne : ∀ z ∈ closedBall c R₁, Q z ≠ 0 := fun z hz =>
    Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (div_ne_zero (hden_ne ρ hρ z hz) (ofReal_ne_zero.mpr hR1_pos.ne'))
  have hg_diff : DiffContOnCl ℂ g (ball c R₁) := by
    have hsub : closedBall c R₁ ⊆ ball c R₂ := closedBall_subset_ball hR1_lt_R2
    have hQd : Differentiable ℂ Q := Differentiable.fun_finsetProd fun ρ _ =>
      (((differentiable_const _).sub ((differentiable_const _).mul (differentiable_id.sub_const c))).div_const _).pow _
    have hg₀d : DifferentiableOn ℂ g₀ (closedBall c R₁) := (hg₀_an.differentiableOn).mono hsub
    refine ⟨(hQd.differentiableOn.mul hg₀d).mono ball_subset_closedBall, ?_⟩
    rw [closure_ball c hR1_pos.ne']
    exact (hQd.continuous.continuousOn.mul hg₀d.continuousOn)
  have hg_ne_ball : ∀ z ∈ closedBall c R₁, g z ≠ 0 := fun z hz =>
    mul_ne_zero (hQ_ne z hz) (hg₀_ne z (closedBall_subset_ball hR1_lt_R2 hz))
  -- On sphere c R₁, ‖g z‖ = ‖Xi z‖ ≤ ‖Xi c‖ * exp (A₀ * (|t| + 2))
  have hg_sphere : ∀ z ∈ sphere c R₁, ‖g z‖ ≤ ‖Xi c‖ * Real.exp (A₀ * (|t| + 2)) := by
    intro z hz
    have hzm : z ∈ closedBall c R₁ := sphere_subset_closedBall hz
    have hzb : z ∈ ball c R₂ := closedBall_subset_ball hR1_lt_R2 hzm
    have hB_prod : ‖∏ ρ ∈ S, (((R₁ : ℂ) * (z - ρ)) / ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))) ^
        analyticOrderNatAt Xi ρ‖ = 1 := by
      rw [norm_prod]
      refine Finset.prod_eq_one fun ρ hρ => ?_
      rw [norm_pow, blaschke_norm_on_sphere hR1_pos (lt_of_le_of_lt (hS_norm_le ρ hρ) hR1_gt) hz, one_pow]
    have hXi_eq : Xi z = (∏ ρ ∈ S, (((R₁ : ℂ) * (z - ρ)) / ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))) ^
        analyticOrderNatAt Xi ρ) * g z := by
      rw [hg₀_eq z hzb]
      dsimp [g, Q]
      rw [← mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ρ hρ => ?_
      rw [← mul_pow]
      congr 1
      have hdne := hden_ne ρ hρ z hzm
      have hR1c : (R₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR1_pos.ne'
      field_simp [hdne, hR1c]
    have hnorm_eq : ‖g z‖ = ‖Xi z‖ := by
      calc ‖g z‖ = 1 * ‖g z‖ := (one_mul _).symm
        _ = ‖∏ ρ ∈ S, (((R₁ : ℂ) * (z - ρ)) / ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))) ^
              analyticOrderNatAt Xi ρ‖ * ‖g z‖ := by rw [hB_prod]
        _ = ‖(∏ ρ ∈ S, (((R₁ : ℂ) * (z - ρ)) / ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))) ^
              analyticOrderNatAt Xi ρ) * g z‖ := (norm_mul _ _).symm
        _ = ‖Xi z‖ := by rw [← hXi_eq]
    rw [hnorm_eq]
    have hz6 : z ∈ closedBall c 6 :=
      Metric.closedBall_subset_closedBall (by linarith) hzm
    have := hrat t z hz6
    rwa [div_le_iff₀ hc_pos, mul_comm] at this
  -- By Maximum Modulus Principle, ‖g z‖ ≤ ‖Xi c‖ * exp (A₀ * (|t| + 2)) on closedBall c R₁
  have hg_le : ∀ z ∈ closedBall c R₁, ‖g z‖ ≤ ‖Xi c‖ * Real.exp (A₀ * (|t| + 2)) := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hg_diff ?_
      (by rwa [closure_ball c hR1_pos.ne'])
    intro w hw
    rw [frontier_ball c hR1_pos.ne'] at hw
    exact hg_sphere w hw
  -- Lower bound ‖g c‖ ≥ ‖Xi c‖
  have hgc_ge : ‖Xi c‖ ≤ ‖g c‖ := by
    have hcm : c ∈ closedBall c R₁ := mem_closedBall_self hR1_pos.le
    have hcb : c ∈ ball c R₂ := mem_ball_self (by linarith)
    have hXi_c : Xi c = (∏ ρ ∈ S, ((c - ρ) / (R₁ : ℂ)) ^ analyticOrderNatAt Xi ρ) * g c := by
      rw [hg₀_eq c hcb]
      dsimp [g, Q]
      rw [← mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [← mul_pow]
      congr 1
      have hR1c : (R₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR1_pos.ne'
      simp [sub_self, mul_zero, sub_zero, sq]
      field_simp [hR1c]
    have hprod_le1 : ‖∏ ρ ∈ S, ((c - ρ) / (R₁ : ℂ)) ^ analyticOrderNatAt Xi ρ‖ ≤ 1 := by
      rw [norm_prod]
      refine Finset.prod_le_one (fun ρ _ => norm_nonneg _) fun ρ hρ => ?_
      rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR1_pos, norm_sub_rev]
      exact pow_le_one₀ (by positivity) ((div_le_one hR1_pos).mpr (le_trans (hS_norm_le ρ hρ) hR1_gt.le))
    rw [hXi_c, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hprod_le1
  -- Apply exists_holomorphic_log_ball + Borel-Caratheodory + Cauchy derivative bound to h = g / g c
  let h : ℂ → ℂ := fun z => g z / g c
  have hgc_ne : g c ≠ 0 := hg_ne_ball c (mem_closedBall_self hR1_pos.le)
  have hh_diff : DifferentiableOn ℂ h (ball c R₁) := hg_diff.differentiableOn.div_const (g c)
  have hh_ne : ∀ z ∈ ball c R₁, h z ≠ 0 := fun z hz =>
    div_ne_zero (hg_ne_ball z (ball_subset_closedBall hz)) hgc_ne
  obtain ⟨L, hLc, hLderiv, hLexp⟩ := exists_holomorphic_log_ball hR1_pos hh_diff hh_ne (div_self hgc_ne)
  let A : ℝ := A₀ * (|t| + 2)
  have hA_pos : 0 < A := by positivity
  have hL_re_le : ∀ z ∈ ball c R₁, (L z).re ≤ A := fun z hz => by
    have hexp_norm : Real.exp (L z).re = ‖h z‖ := by rw [← Complex.norm_exp, hLexp z hz]
    have hhz_le : ‖h z‖ ≤ Real.exp A := by
      dsimp [h]
      rw [norm_div]
      calc ‖g z‖ / ‖g c‖ ≤ (‖Xi c‖ * Real.exp A) / ‖Xi c‖ :=
            div_le_div₀ (by positivity) (hg_le z (ball_subset_closedBall hz)) hc_pos hgc_ge
        _ = Real.exp A := mul_div_cancel_left₀ _ hc_pos.ne'
    rw [← Real.exp_le_exp, hexp_norm]
    exact hhz_le
  have hL_bound : ∀ z ∈ closedBall c (24 / 5), ‖L z‖ ≤ 24 * A := fun z hz => by
    let L0 : ℂ → ℂ := fun w => L (c + w)
    have hL0_diff : DifferentiableOn ℂ L0 (ball 0 (26 / 5)) := fun w hw => by
      have hwR : c + w ∈ ball c R₁ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        have : ‖w‖ < 26 / 5 := by simpa [mem_ball, dist_eq_norm] using hw
        linarith
      exact ((hLderiv (c + w) hwR).comp w ((hasDerivAt_id w).const_add c)).differentiableAt.differentiableWithinAt
    have hL0_re : Set.MapsTo L0 (ball 0 (26 / 5)) {w : ℂ | w.re ≤ A} := fun w hw => by
      have hwR : c + w ∈ ball c R₁ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        have : ‖w‖ < 26 / 5 := by simpa [mem_ball, dist_eq_norm] using hw
        linarith
      exact hL_re_le (c + w) hwR
    have hzw : z - c ∈ ball 0 (26 / 5) := by
      rw [mem_ball, dist_zero_right]
      have : ‖z - c‖ ≤ 24 / 5 := by simpa [mem_closedBall, dist_eq_norm] using hz
      linarith
    have hbc := Complex.borelCaratheodory_zero hA_pos hL0_diff hL0_re (by norm_num) hzw (by simp [L0, hLc])
    have hzc_le : ‖z - c‖ ≤ 24 / 5 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hL0_eq : L0 (z - c) = L z := by simp [L0]
    rw [hL0_eq] at hbc
    calc ‖L z‖ ≤ 2 * A * ‖z - c‖ / (26 / 5 - ‖z - c‖) := hbc
      _ ≤ 2 * A * (24 / 5) / (26 / 5 - 24 / 5) :=
          div_le_div₀ (by positivity) (by nlinarith) (by norm_num) (by linarith)
      _ = 24 * A := by ring
  have hlogg_bound : ∀ z ∈ closedBall c (22 / 5), ‖logDeriv g z‖ ≤ 60 * A := fun z hz => by
    have hzR : z ∈ ball c R₁ := by
      have : ‖z - c‖ ≤ 22 / 5 := by simpa [mem_closedBall, dist_eq_norm] using hz
      rw [mem_ball, dist_eq_norm]; linarith
    have hld_eq : deriv L z = logDeriv g z := by
      rw [(hLderiv z hzR).deriv]
      dsimp [h]
      rw [logDeriv_apply, logDeriv_apply, deriv_div_const, div_div_div_cancel_right₀ hgc_ne]
    rw [← hld_eq]
    have hsub : closedBall z (2 / 5) ⊆ closedBall c (24 / 5) := fun w hw => by
      have h1 : ‖w - z‖ ≤ 2 / 5 := by simpa [mem_closedBall, dist_eq_norm] using hw
      have h2 : ‖z - c‖ ≤ 22 / 5 := by simpa [mem_closedBall, dist_eq_norm] using hz
      rw [mem_closedBall, dist_eq_norm]
      calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
        _ ≤ 24 / 5 := by linarith
    have hL_dc : DiffContOnCl ℂ L (ball z (2 / 5)) := by
      have hL_diff_cb : DifferentiableOn ℂ L (closedBall z (2 / 5)) := fun w hw => by
        have hwR : w ∈ ball c R₁ := by
          have : ‖w - c‖ ≤ 24 / 5 := by simpa [mem_closedBall, dist_eq_norm] using hsub hw
          rw [mem_ball, dist_eq_norm]; linarith
        exact (hLderiv w hwR).differentiableAt.differentiableWithinAt
      refine ⟨hL_diff_cb.mono ball_subset_closedBall, ?_⟩
      rw [closure_ball z (by norm_num)]
      exact hL_diff_cb.continuousOn
    have hcd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 2 / 5) (C := 24 * A)
      (by norm_num) hL_dc fun w hw => hL_bound w (hsub (sphere_subset_closedBall hw))
    linarith
  -- Assemble the final statement
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    exact ⟨((hS_spec ρ).mp hρ).2,
      ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hR2_le) ((hS_spec ρ).mp hρ).1⟩
  · intro ρ hρ0 hρm
    rw [hS_spec]
    have : ‖ρ - c‖ ≤ 26 / 5 := by simpa [mem_closedBall, dist_eq_norm] using hρm
    exact ⟨by rw [mem_ball, dist_eq_norm]; linarith, hρ0⟩
  · exact hS_cnt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro z hz hz_ne
    have hzb : z ∈ ball c R₂ := by
      have : ‖z - c‖ ≤ 22 / 5 := by simpa [mem_closedBall, dist_eq_norm] using hz
      rw [mem_ball, dist_eq_norm]; linarith
    have hzm : z ∈ closedBall c R₁ := by
      have : ‖z - c‖ ≤ 22 / 5 := by simpa [mem_closedBall, dist_eq_norm] using hz
      rw [mem_closedBall, dist_eq_norm]; linarith
    have hzr_ne : ∀ ρ ∈ S, z - ρ ≠ 0 := fun ρ hρ h0 => by
      have : z = ρ := sub_eq_zero.mp h0
      rw [this] at hz_ne
      exact hz_ne ((hS_spec ρ).mp hρ).2
    -- Compute logDeriv Xi z = ∑_{ρ ∈ S} m_ρ/(z - ρ) + logDeriv g₀ z
    have hld_Xi : logDeriv Xi z = (∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) / (z - ρ)) + logDeriv g₀ z := by
      have hev : Xi =ᶠ[𝓝 z] fun w => (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) * g₀ w := by
        filter_upwards [isOpen_ball.mem_nhds hzb] with w hw
        exact hg₀_eq w hw
      have hld_eq : logDeriv Xi z = logDeriv (fun w => (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) * g₀ w) z := by
        rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
      rw [hld_eq]
      have hP_ne : (∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt Xi ρ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hzr_ne ρ hρ)
      have hP_diff : DifferentiableAt ℂ (fun w => ∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) z :=
        DifferentiableAt.fun_finsetProd fun ρ _ => ((differentiableAt_id.sub_const ρ).pow _)
      rw [logDeriv_mul z hP_ne (hg₀_ne z hzb) hP_diff (hg₀_an z hzb).differentiableAt,
        show logDeriv (fun w => ∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) z =
            ∑ ρ ∈ S, logDeriv (fun w => (w - ρ) ^ analyticOrderNatAt Xi ρ) z from
          logDeriv_finset_prod S (fun ρ _ => (differentiableAt_id.sub_const ρ).pow _)
            (fun ρ hρ => pow_ne_zero _ (hzr_ne ρ hρ))]
      congr 1
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hd : HasDerivAt (fun w : ℂ => (w - ρ) ^ analyticOrderNatAt Xi ρ)
          ((analyticOrderNatAt Xi ρ : ℂ) * (z - ρ) ^ (analyticOrderNatAt Xi ρ - 1)) z := by
        simpa using ((hasDerivAt_id z).sub_const ρ).fun_pow (analyticOrderNatAt Xi ρ)
      rw [logDeriv_apply, hd.deriv]
      cases hm : analyticOrderNatAt Xi ρ with
      | zero => simp
      | succ k =>
        rw [Nat.succ_sub_one, pow_succ]
        have hne := hzr_ne ρ hρ
        have hpk : (z - ρ) ^ k ≠ 0 := pow_ne_zero k hne
        field_simp [hne, hpk]
    -- Compute logDeriv g z = logDeriv Q z + logDeriv g₀ z
    have hld_g : logDeriv g z = (∑ ρ ∈ S, -(analyticOrderNatAt Xi ρ : ℂ) * conj (ρ - c) /
        ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))) + logDeriv g₀ z := by
      have hQd : DifferentiableAt ℂ Q z :=
        DifferentiableAt.fun_finsetProd fun ρ _ =>
          (((differentiableAt_const _).sub ((differentiableAt_const _).mul (differentiableAt_id.sub_const c))).div_const _).pow _
      rw [show g = fun w => Q w * g₀ w from rfl,
        logDeriv_mul z (hQ_ne z hzm) (hg₀_ne z hzb) hQd (hg₀_an z hzb).differentiableAt,
        show logDeriv Q z = ∑ ρ ∈ S, logDeriv (fun w => (((R₁ : ℂ) ^ 2 - conj (ρ - c) * (w - c)) / (R₁ : ℂ)) ^ analyticOrderNatAt Xi ρ) z from
          logDeriv_finset_prod S
            (fun ρ _ => (((differentiableAt_const _).sub ((differentiableAt_const _).mul (differentiableAt_id.sub_const c))).div_const _).pow _)
            (fun ρ hρ => pow_ne_zero _ (div_ne_zero (hden_ne ρ hρ z hzm) (ofReal_ne_zero.mpr hR1_pos.ne')))]
      congr 1
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      let u : ℂ → ℂ := fun w => ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (w - c)) / (R₁ : ℂ)
      have hu_ne : u z ≠ 0 := div_ne_zero (hden_ne ρ hρ z hzm) (ofReal_ne_zero.mpr hR1_pos.ne')
      have hu_d : HasDerivAt u (-conj (ρ - c) / (R₁ : ℂ)) z := by
        have h1 : HasDerivAt (fun w : ℂ => (R₁ : ℂ) ^ 2 - conj (ρ - c) * (w - c)) (-conj (ρ - c)) z := by
          simpa using ((hasDerivAt_id z).sub_const c).const_mul (conj (ρ - c)) |>.const_sub ((R₁ : ℂ) ^ 2)
        exact h1.div_const (R₁ : ℂ)
      have hd : HasDerivAt (fun w => u w ^ analyticOrderNatAt Xi ρ)
          ((analyticOrderNatAt Xi ρ : ℂ) * u z ^ (analyticOrderNatAt Xi ρ - 1) * (-conj (ρ - c) / (R₁ : ℂ))) z :=
        hu_d.pow (analyticOrderNatAt Xi ρ)
      rw [logDeriv_apply, hd.deriv]
      cases hm : analyticOrderNatAt Xi ρ with
      | zero => simp
      | succ k =>
        rw [Nat.succ_sub_one, pow_succ]
        have hpk : u z ^ k ≠ 0 := pow_ne_zero k hu_ne
        have hR1c : (R₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR1_pos.ne'
        have hdne := hden_ne ρ hρ z hzm
        dsimp [u] at hpk hu_ne ⊢
        field_simp [hpk, hu_ne, hR1c, hdne]
    -- Hence logDeriv Xi z - ∑ m_ρ/(z - ρ) = logDeriv g z - logDeriv Q z
    have hdiff_eq : logDeriv Xi z - ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) / (z - ρ) =
        logDeriv g z - ∑ ρ ∈ S, -(analyticOrderNatAt Xi ρ : ℂ) * conj (ρ - c) /
          ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c)) := by
      rw [hld_Xi, hld_g]; ring
    rw [hdiff_eq]
    have hQ_sum : ‖∑ ρ ∈ S, -(analyticOrderNatAt Xi ρ : ℂ) * conj (ρ - c) /
        ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))‖ ≤ 2 * C_N * (|t| + 2) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ ρ ∈ S, ‖-(analyticOrderNatAt Xi ρ : ℂ) * conj (ρ - c) /
          ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))‖ ≤ 2 * (analyticOrderNatAt Xi ρ : ℝ) := fun ρ hρ => by
        rw [norm_div, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_conj]
        have hρle : ‖ρ - c‖ ≤ 26 / 5 := hS_norm_le ρ hρ
        have hzle : ‖z - c‖ ≤ 22 / 5 := by simpa [mem_closedBall, dist_eq_norm] using hz
        have hden_ge : (4 : ℝ) ≤ ‖(R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c)‖ := by
          have h1 := norm_sub_norm_le ((R₁ : ℂ) ^ 2) (conj (ρ - c) * (z - c))
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR1_pos,
            norm_mul, Complex.norm_conj] at h1
          nlinarith [norm_nonneg (ρ - c), norm_nonneg (z - c)]
        have hnum_le : (analyticOrderNatAt Xi ρ : ℝ) * ‖ρ - c‖ ≤ (analyticOrderNatAt Xi ρ : ℝ) * (26 / 5) :=
          mul_le_mul_of_nonneg_left hρle (Nat.cast_nonneg _)
        calc (analyticOrderNatAt Xi ρ : ℝ) * ‖ρ - c‖ / ‖(R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c)‖
            ≤ ((analyticOrderNatAt Xi ρ : ℝ) * (26 / 5)) / 4 :=
              div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
          _ ≤ 2 * (analyticOrderNatAt Xi ρ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt Xi ρ)]
      calc ∑ ρ ∈ S, ‖-(analyticOrderNatAt Xi ρ : ℂ) * conj (ρ - c) / ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))‖
          ≤ ∑ ρ ∈ S, 2 * (analyticOrderNatAt Xi ρ : ℝ) := Finset.sum_le_sum hterm
        _ = 2 * ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * (C_N * (|t| + 2)) := mul_le_mul_of_nonneg_left hS_cnt (by norm_num)
        _ = 2 * C_N * (|t| + 2) := by ring
    calc ‖logDeriv g z - ∑ ρ ∈ S, -(analyticOrderNatAt Xi ρ : ℂ) * conj (ρ - c) /
          ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))‖
        ≤ ‖logDeriv g z‖ + ‖∑ ρ ∈ S, -(analyticOrderNatAt Xi ρ : ℂ) * conj (ρ - c) /
            ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))‖ := norm_sub_le _ _
      _ ≤ 60 * A + 2 * C_N * (|t| + 2) := add_le_add (hlogg_bound z hz) hQ_sum
      _ ≤ max C_N (100 * A₀ + 10 * C_N) * (|t| + 2) := by
          have hle : 100 * A₀ + 10 * C_N ≤ max C_N (100 * A₀ + 10 * C_N) := le_max_right _ _
          dsimp [A]
          nlinarith [abs_nonneg t]

lemma exists_avoiding_point (Y : Finset ℝ) (n : ℕ) :
    ∃ T : ℝ, (n : ℝ) < T ∧ T < (n : ℝ) + 1 ∧
      ∀ y ∈ Y, (1 : ℝ) / (2 * ((Y.card : ℝ) + 1)) ≤ |T - y| := by
  let M : ℕ := Y.card
  let I : ℕ → Set ℝ := fun k => Ioo ((n : ℝ) + (k : ℝ) / (M + 1 : ℝ)) ((n : ℝ) + ((k : ℝ) + 1) / (M + 1 : ℝ))
  have hdisj : ∀ j k : ℕ, j ≠ k → Disjoint (I j) (I k) := fun j k hjk => by
    rw [Set.disjoint_left]
    intro x hxj hxk
    have hM : (0 : ℝ) < M + 1 := by positivity
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hj1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      have : (n : ℝ) + ((j : ℝ) + 1) / (M + 1 : ℝ) ≤ (n : ℝ) + (k : ℝ) / (M + 1 : ℝ) :=
        add_le_add le_rfl (div_le_div_of_nonneg_right hj1 hM.le)
      linarith [hxj.2, hxk.1]
    · have hk1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hgt
      have : (n : ℝ) + ((k : ℝ) + 1) / (M + 1 : ℝ) ≤ (n : ℝ) + (j : ℝ) / (M + 1 : ℝ) :=
        add_le_add le_rfl (div_le_div_of_nonneg_right hk1 hM.le)
      linarith [hxj.1, hxk.2]
  have hex : ∃ k ∈ Finset.range (M + 1), ∀ y ∈ Y, y ∉ I k := by
    by_contra hall
    push Not at hall
    choose f hfY hfI using hall
    have hinj : Set.InjOn (fun k => if hk : k ∈ Finset.range (M + 1) then f k hk else 0) (Finset.range (M + 1)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe] at ha hb
      simp only [ha, hb, dif_pos] at hab
      by_contra hne
      have h1 := hfI a ha
      rw [hab] at h1
      exact Set.disjoint_left.mp (hdisj a b hne) h1 (hfI b hb)
    have hcard := Finset.card_le_card_of_injOn
      (fun k => if hk : k ∈ Finset.range (M + 1) then f k hk else 0)
      (fun k hk => by simp only [Finset.mem_coe] at hk ⊢; simp only [hk, dif_pos]; exact hfY k hk)
      hinj
    rw [Finset.card_range] at hcard
    omega
  obtain ⟨k, hk_mem, hk_avoid⟩ := hex
  have hk_lt : k < M + 1 := Finset.mem_range.mp hk_mem
  have hM : (0 : ℝ) < M + 1 := by positivity
  let T : ℝ := (n : ℝ) + ((k : ℝ) + 1 / 2) / (M + 1 : ℝ)
  refine ⟨T, ?_, ?_, fun y hy => ?_⟩
  · have : (0 : ℝ) < ((k : ℝ) + 1 / 2) / (M + 1 : ℝ) := div_pos (by positivity) hM
    linarith
  · have hk1 : (k : ℝ) + 1 / 2 < M + 1 := by
      have : (k : ℝ) + 1 ≤ M + 1 := by exact_mod_cast hk_lt
      linarith
    have : ((k : ℝ) + 1 / 2) / (M + 1 : ℝ) < 1 := (div_lt_one hM).mpr hk1
    linarith
  · have hnot := hk_avoid y hy
    simp only [I, mem_Ioo, not_and_or, not_lt] at hnot
    rcases hnot with hle | hge
    · have hsub : (1 : ℝ) / (2 * (M + 1 : ℝ)) ≤ T - y := by
        dsimp [T]; have : (1 : ℝ) / (2 * (M + 1 : ℝ)) = ((k : ℝ) + 1 / 2) / (M + 1 : ℝ) - (k : ℝ) / (M + 1 : ℝ) := by
          field_simp; ring
        linarith
      exact hsub.trans (le_abs_self _)
    · have hsub : (1 : ℝ) / (2 * (M + 1 : ℝ)) ≤ y - T := by
        dsimp [T]; have : (1 : ℝ) / (2 * (M + 1 : ℝ)) = ((k : ℝ) + 1) / (M + 1 : ℝ) - ((k : ℝ) + 1 / 2) / (M + 1 : ℝ) := by
          field_simp; ring
        linarith
      exact hsub.trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)

lemma exists_good_horizontal_lines :
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ T : ℝ, (n : ℝ) < T ∧ T < (n : ℝ) + 1 ∧
        (∀ ρ : ℂ, Xi ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T) ∧
        (∀ σ ∈ Icc (-1 : ℝ) 2,
          ‖logDeriv Xi ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C_H * ((n : ℝ) + 2) ^ 2 ∧
          ‖logDeriv Xi ((σ : ℂ) - (T : ℂ) * I)‖ ≤ C_H * ((n : ℝ) + 2) ^ 2) := by
  obtain ⟨C_L, hC_L, hL⟩ := Xi_logDeriv_landau
  refine ⟨C_L + 4 * C_L * (2 * C_L + 1), by positivity, fun n hn => ?_⟩
  obtain ⟨Sp, hSp_mem, hSp_cov, hSp_cnt, hSp_ld⟩ := hL (n : ℝ)
  obtain ⟨Sm, hSm_mem, hSm_cov, hSm_cnt, hSm_ld⟩ := hL (-(n : ℝ))
  let Y : Finset ℝ := Sp.image Complex.im ∪ Sm.image (fun ρ => -ρ.im)
  obtain ⟨T, hTn, hTn1, hTavoid⟩ := exists_avoiding_point Y n
  have hY_card : (Y.card : ℝ) ≤ 2 * C_L * ((n : ℝ) + 2) := by
    have h1 : (Sp.card : ℝ) ≤ ∑ ρ ∈ Sp, (analyticOrderNatAt Xi ρ : ℝ) := by
      rw [show (Sp.card : ℝ) = ∑ _ρ ∈ Sp, (1 : ℝ) by simp]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have h0 : Xi ρ = 0 := (hSp_mem ρ hρ).1
      have hpos : 1 ≤ analyticOrderNatAt Xi ρ := by
        by_contra hlt
        have hzero : analyticOrderNatAt Xi ρ = 0 := by omega
        exact (analyticOrderNatAt_Xi_eq_zero_iff ρ).mp hzero h0
      exact_mod_cast hpos
    have h2 : (Sm.card : ℝ) ≤ ∑ ρ ∈ Sm, (analyticOrderNatAt Xi ρ : ℝ) := by
      rw [show (Sm.card : ℝ) = ∑ _ρ ∈ Sm, (1 : ℝ) by simp]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have h0 : Xi ρ = 0 := (hSm_mem ρ hρ).1
      have hpos : 1 ≤ analyticOrderNatAt Xi ρ := by
        by_contra hlt
        have hzero : analyticOrderNatAt Xi ρ = 0 := by omega
        exact (analyticOrderNatAt_Xi_eq_zero_iff ρ).mp hzero h0
      exact_mod_cast hpos
    have hY_le : Y.card ≤ Sp.card + Sm.card :=
      (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
    have hY_r : (Y.card : ℝ) ≤ (Sp.card : ℝ) + (Sm.card : ℝ) := by exact_mod_cast hY_le
    have habs_n : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
    have habs_neg : |-(n : ℝ)| = n := by rw [abs_neg, habs_n]
    rw [habs_n] at hSp_cnt
    rw [habs_neg] at hSm_cnt
    linarith
  have hdist_pos : ∀ y ∈ Y, (1 : ℝ) / (2 * (2 * C_L + 1) * ((n : ℝ) + 2)) ≤ |T - y| := fun y hy => by
    have h1 := hTavoid y hy
    have hle : (Y.card : ℝ) + 1 ≤ (2 * C_L + 1) * ((n : ℝ) + 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    refine le_trans ?_ h1
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hno_zero : ∀ ρ : ℂ, Xi ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T := fun ρ hρ0 => by
    have hstrip := (Xi_eq_zero_iff ρ).mp hρ0
    constructor
    · intro him
      have hmem : ρ ∈ closedBall (3 + ((n : ℝ) : ℂ) * I) (26 / 5) := by
        rw [mem_closedBall, dist_eq_norm]
        have hre : |ρ.re - 3| ≤ 3 := by rw [abs_le]; constructor <;> linarith [hstrip.1, hstrip.2.1]
        have him' : |ρ.im - n| ≤ 1 := by rw [him, abs_le]; constructor <;> linarith
        have htri := norm_le_abs_re_add_abs_im (ρ - (3 + ((n : ℝ) : ℂ) * I))
        have hre_eq : (ρ - (3 + ((n : ℝ) : ℂ) * I)).re = ρ.re - 3 := by simp
        have him_eq : (ρ - (3 + ((n : ℝ) : ℂ) * I)).im = ρ.im - (n : ℝ) := by simp
        rw [hre_eq, him_eq] at htri
        linarith
      have hρS : ρ ∈ Sp := hSp_cov ρ hρ0 hmem
      have hρY : ρ.im ∈ Y := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hρS)
      have := hdist_pos ρ.im hρY
      rw [him, sub_self, abs_zero] at this
      have hpos : (0 : ℝ) < 1 / (2 * (2 * C_L + 1) * ((n : ℝ) + 2)) := by positivity
      linarith
    · intro him
      have hmem : ρ ∈ closedBall (3 + ((-(n : ℝ) : ℝ) : ℂ) * I) (26 / 5) := by
        rw [mem_closedBall, dist_eq_norm]
        have hre : |ρ.re - 3| ≤ 3 := by rw [abs_le]; constructor <;> linarith [hstrip.1, hstrip.2.1]
        have him' : |ρ.im + (n : ℝ)| ≤ 1 := by rw [him, abs_le]; constructor <;> linarith
        have htri := norm_le_abs_re_add_abs_im (ρ - (3 + ((-(n : ℝ) : ℝ) : ℂ) * I))
        have hre_eq : (ρ - (3 + ((-(n : ℝ) : ℝ) : ℂ) * I)).re = ρ.re - 3 := by simp
        have him_eq : (ρ - (3 + ((-(n : ℝ) : ℝ) : ℂ) * I)).im = ρ.im + (n : ℝ) := by simp
        rw [hre_eq, him_eq] at htri
        linarith
      have hρS : ρ ∈ Sm := hSm_cov ρ hρ0 hmem
      have hρY : -ρ.im ∈ Y := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hρS)
      have := hdist_pos (-ρ.im) hρY
      rw [him, neg_neg, sub_self, abs_zero] at this
      have hpos : (0 : ℝ) < 1 / (2 * (2 * C_L + 1) * ((n : ℝ) + 2)) := by positivity
      linarith
  refine ⟨T, hTn, hTn1, hno_zero, fun σ hσ => ?_⟩
  have hbound_aux : ∀ (s_t : ℝ) (z : ℂ) (S : Finset ℂ),
      (∀ ρ ∈ S, (1 : ℝ) / (2 * (2 * C_L + 1) * ((n : ℝ) + 2)) ≤ |z.im - ρ.im|) →
      (∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℝ)) ≤ C_L * ((n : ℝ) + 2) →
      ‖logDeriv Xi z - ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) / (z - ρ)‖ ≤ C_L * ((n : ℝ) + 2) →
      ‖logDeriv Xi z‖ ≤ (C_L + 4 * C_L * (2 * C_L + 1)) * ((n : ℝ) + 2) ^ 2 := fun _ z S hsep hcntS hldS => by
    have hsum_le : ‖∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) / (z - ρ)‖ ≤
        2 * C_L * (2 * C_L + 1) * ((n : ℝ) + 2) ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ ρ ∈ S, ‖(analyticOrderNatAt Xi ρ : ℂ) / (z - ρ)‖ ≤
          2 * (2 * C_L + 1) * ((n : ℝ) + 2) * (analyticOrderNatAt Xi ρ : ℝ) := fun ρ hρ => by
        rw [norm_div, Complex.norm_natCast]
        have hge : (1 : ℝ) / (2 * (2 * C_L + 1) * ((n : ℝ) + 2)) ≤ ‖z - ρ‖ :=
          (hsep ρ hρ).trans (by simpa using abs_im_le_norm (z - ρ))
        have hpos : (0 : ℝ) < 1 / (2 * (2 * C_L + 1) * ((n : ℝ) + 2)) := by positivity
        calc (analyticOrderNatAt Xi ρ : ℝ) / ‖z - ρ‖
            ≤ (analyticOrderNatAt Xi ρ : ℝ) / (1 / (2 * (2 * C_L + 1) * ((n : ℝ) + 2))) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hge
          _ = 2 * (2 * C_L + 1) * ((n : ℝ) + 2) * (analyticOrderNatAt Xi ρ : ℝ) := by field_simp
      calc ∑ ρ ∈ S, ‖(analyticOrderNatAt Xi ρ : ℂ) / (z - ρ)‖
          ≤ ∑ ρ ∈ S, 2 * (2 * C_L + 1) * ((n : ℝ) + 2) * (analyticOrderNatAt Xi ρ : ℝ) := Finset.sum_le_sum hterm
        _ = 2 * (2 * C_L + 1) * ((n : ℝ) + 2) * ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * (2 * C_L + 1) * ((n : ℝ) + 2) * (C_L * ((n : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hcntS (by positivity)
        _ = 2 * C_L * (2 * C_L + 1) * ((n : ℝ) + 2) ^ 2 := by ring
    have htri := norm_le_norm_sub_add (logDeriv Xi z) (∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) / (z - ρ))
    have h1 : C_L * ((n : ℝ) + 2) ≤ C_L * ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have habs_n : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
  have habs_neg : |-(n : ℝ)| = n := by rw [abs_neg, habs_n]
  constructor
  · let z : ℂ := (σ : ℂ) + (T : ℂ) * I
    have hz_ball : z ∈ closedBall (3 + ((n : ℝ) : ℂ) * I) (22 / 5) := by
      rw [mem_closedBall, dist_eq_norm]
      have hsq : ‖z - (3 + ((n : ℝ) : ℂ) * I)‖ ^ 2 ≤ (22 / 5 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre : (z - (3 + ((n : ℝ) : ℂ) * I)).re = σ - 3 := by simp [z]
        have him : (z - (3 + ((n : ℝ) : ℂ) * I)).im = T - n := by simp [z]
        rw [hre, him]; nlinarith [hσ.1, hσ.2]
      nlinarith [norm_nonneg (z - (3 + ((n : ℝ) : ℂ) * I))]
    have hz_ne : Xi z ≠ 0 := fun h0 => (hno_zero z h0).1 (by simp [z])
    exact hbound_aux n z Sp
      (fun ρ hρ => by
        have := hdist_pos ρ.im (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hρ))
        simpa [z] using this)
      (by rwa [habs_n] at hSp_cnt)
      (by simpa [habs_n] using hSp_ld z hz_ball hz_ne)
  · let z : ℂ := (σ : ℂ) - (T : ℂ) * I
    have hz_ball : z ∈ closedBall (3 + ((-(n : ℝ) : ℝ) : ℂ) * I) (22 / 5) := by
      rw [mem_closedBall, dist_eq_norm]
      have hsq : ‖z - (3 + ((-(n : ℝ) : ℝ) : ℂ) * I)‖ ^ 2 ≤ (22 / 5 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre : (z - (3 + ((-(n : ℝ) : ℝ) : ℂ) * I)).re = σ - 3 := by simp [z]
        have him : (z - (3 + ((-(n : ℝ) : ℝ) : ℂ) * I)).im = -(T - n) := by simp [z]; ring
        rw [hre, him]; nlinarith [hσ.1, hσ.2]
      nlinarith [norm_nonneg (z - (3 + ((-(n : ℝ) : ℝ) : ℂ) * I))]
    have hz_ne : Xi z ≠ 0 := fun h0 => (hno_zero z h0).2 (by simp [z])
    exact hbound_aux (-n) z Sm
      (fun ρ hρ => by
        have := hdist_pos (-ρ.im) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hρ))
        rw [show z.im = -T by simp [z], show -T - ρ.im = -(T - (-ρ.im)) by ring, abs_neg]
        exact this)
      (by rwa [habs_neg] at hSm_cnt)
      (by simpa [habs_neg] using hSm_ld z hz_ball hz_ne)

/- Section 4: Rectangle Residue Formula and Contour Integral Identity -/

def rectInt (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  ((∫ x in x₁..x₂, f ((x : ℂ) + (y₁ : ℂ) * I)) - (∫ x in x₁..x₂, f ((x : ℂ) + (y₂ : ℂ) * I))) +
    I * ((∫ y in y₁..y₂, f ((x₂ : ℂ) + (y : ℂ) * I)) - (∫ y in y₁..y₂, f ((x₁ : ℂ) + (y : ℂ) * I)))

lemma rectInt_eq_zero_of_differentiableOn {f : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : DifferentiableOn ℂ f (uIcc x₁ x₂ ×ℂ uIcc y₁ y₂)) :
    rectInt f x₁ x₂ y₁ y₂ = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((x₁ : ℂ) + (y₁ : ℂ) * I) ((x₂ : ℂ) + (y₂ : ℂ) * I) (by simpa using hf)
  simp only [smul_eq_mul, add_re, ofReal_re, mul_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_zero, add_zero, add_im, zero_add] at h
  unfold rectInt
  linear_combination h

def rectEdge (x₁ x₂ y₁ y₂ : ℝ) : Set ℂ :=
  {z | (z.re ∈ uIcc x₁ x₂ ∧ (z.im = y₁ ∨ z.im = y₂)) ∨ ((z.re = x₁ ∨ z.re = x₂) ∧ z.im ∈ uIcc y₁ y₂)}

lemma rectInt_congr {f g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (h : EqOn f g (rectEdge x₁ x₂ y₁ y₂)) : rectInt f x₁ x₂ y₁ y₂ = rectInt g x₁ x₂ y₁ y₂ := by
  unfold rectInt
  have hb : ∫ x in x₁..x₂, f ((x : ℂ) + (y₁ : ℂ) * I) = ∫ x in x₁..x₂, g ((x : ℂ) + (y₁ : ℂ) * I) :=
    intervalIntegral.integral_congr fun x hx => h (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)
  have ht : ∫ x in x₁..x₂, f ((x : ℂ) + (y₂ : ℂ) * I) = ∫ x in x₁..x₂, g ((x : ℂ) + (y₂ : ℂ) * I) :=
    intervalIntegral.integral_congr fun x hx => h (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
  have hr : ∫ y in y₁..y₂, f ((x₂ : ℂ) + (y : ℂ) * I) = ∫ y in y₁..y₂, g ((x₂ : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_congr fun y hy => h (Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)
  have hl : ∫ y in y₁..y₂, f ((x₁ : ℂ) + (y : ℂ) * I) = ∫ y in y₁..y₂, g ((x₁ : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_congr fun y hy => h (Or.inr ⟨Or.inl (by simp), by simpa using hy⟩)
  rw [hb, ht, hr, hl]

lemma rectInt_add {f g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : ContinuousOn f (rectEdge x₁ x₂ y₁ y₂)) (hg : ContinuousOn g (rectEdge x₁ x₂ y₁ y₂)) :
    rectInt (fun s => f s + g s) x₁ x₂ y₁ y₂ = rectInt f x₁ x₂ y₁ y₂ + rectInt g x₁ x₂ y₁ y₂ := by
  have h1 : ∀ y, (y = y₁ ∨ y = y₂) → IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume x₁ x₂ :=
    fun y hy => (hf.comp (by fun_prop) fun x hx => Or.inl ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  have h2 : ∀ y, (y = y₁ ∨ y = y₂) → IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * I)) volume x₁ x₂ :=
    fun y hy => (hg.comp (by fun_prop) fun x hx => Or.inl ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  have h3 : ∀ x, (x = x₁ ∨ x = x₂) → IntervalIntegrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume y₁ y₂ :=
    fun x hx => (hf.comp (by fun_prop) fun y hy => Or.inr ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  have h4 : ∀ x, (x = x₁ ∨ x = x₂) → IntervalIntegrable (fun y : ℝ => g ((x : ℂ) + (y : ℂ) * I)) volume y₁ y₂ :=
    fun x hx => (hg.comp (by fun_prop) fun y hy => Or.inr ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  unfold rectInt
  rw [intervalIntegral.integral_add (h1 y₁ (Or.inl rfl)) (h2 y₁ (Or.inl rfl)),
    intervalIntegral.integral_add (h1 y₂ (Or.inr rfl)) (h2 y₂ (Or.inr rfl)),
    intervalIntegral.integral_add (h3 x₂ (Or.inr rfl)) (h4 x₂ (Or.inr rfl)),
    intervalIntegral.integral_add (h3 x₁ (Or.inl rfl)) (h4 x₁ (Or.inl rfl))]; ring

lemma rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) :
    rectInt (fun s => c * f s) x₁ x₂ y₁ y₂ = c * rectInt f x₁ x₂ y₁ y₂ := by
  unfold rectInt; simp only [intervalIntegral.integral_const_mul]; ring

lemma rectInt_sub {f g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : ContinuousOn f (rectEdge x₁ x₂ y₁ y₂)) (hg : ContinuousOn g (rectEdge x₁ x₂ y₁ y₂)) :
    rectInt (fun s => f s - g s) x₁ x₂ y₁ y₂ = rectInt f x₁ x₂ y₁ y₂ - rectInt g x₁ x₂ y₁ y₂ := by
  have heq : (fun s => f s - g s) = fun s => f s + (-1 : ℂ) * g s := by ext s; ring
  have hneg : ContinuousOn (fun s => (-1 : ℂ) * g s) (rectEdge x₁ x₂ y₁ y₂) := continuousOn_const.mul hg
  rw [heq, rectInt_add hf hneg, rectInt_const_mul]; ring

lemma rectInt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (rectEdge x₁ x₂ y₁ y₂)) :
    rectInt (fun z => ∑ i ∈ s, f i z) x₁ x₂ y₁ y₂ = ∑ i ∈ s, rectInt (f i) x₁ x₂ y₁ y₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rectInt]
  | @insert a t ha ih =>
    have heq : (fun z => ∑ i ∈ insert a t, f i z) = fun z => f a z + ∑ i ∈ t, f i z := by
      ext z; exact Finset.sum_insert ha
    have hct : ContinuousOn (fun z => ∑ i ∈ t, f i z) (rectEdge x₁ x₂ y₁ y₂) :=
      continuousOn_finsetSum t fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [heq, rectInt_add (hf a (Finset.mem_insert_self a t)) hct,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

lemma log_sub_log_rot {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Complex.log ((u : ℂ) + (v : ℂ) * I) - Complex.log ((v : ℂ) - (u : ℂ) * I) = (π / 2 : ℂ) * I := by
  let w : ℂ := (v : ℂ) - (u : ℂ) * I
  have hw_eq : (u : ℂ) + (v : ℂ) * I = w * I := by dsimp [w]; ring_nf; simp [I_sq]
  rw [hw_eq, Complex.log, Complex.log]
  have hnorm : ‖w * I‖ = ‖w‖ := by rw [norm_mul, Complex.norm_I, mul_one]
  have hw_re : 0 < w.re := by simp [w, hv]
  have hw_im : w.im < 0 := by simp [w, hu]
  have harg_lt0 : w.arg < 0 := Complex.arg_neg_iff.mpr hw_im
  have harg_gt : -(π / 2) < w.arg := by
    have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
    exact (abs_lt.mp h).1
  have harg_mul : (w * I).arg = w.arg + π / 2 := by
    have hw_ne : w ≠ 0 := fun h => by rw [h, zero_re] at hw_re; exact lt_irrefl 0 hw_re
    have hcos : w = (‖w‖ : ℂ) * cexp ((w.arg : ℂ) * I) := (Complex.norm_mul_exp_arg_mul_I w).symm
    have hprod : w * I = (‖w * I‖ : ℂ) * cexp (((w.arg + π / 2 : ℝ) : ℂ) * I) := by
      rw [hnorm, show (((w.arg + π / 2 : ℝ) : ℂ) * I) = (w.arg : ℂ) * I + (π / 2 : ℂ) * I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← mul_assoc, ← hcos]
    have hmem : w.arg + π / 2 ∈ Ioc (-π) π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have h2 := Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr (mul_ne_zero hw_ne I_ne_zero)) hmem
    rw [← Complex.exp_mul_I, ← hprod] at h2
    exact h2
  rw [hnorm, harg_mul]
  push_cast; ring

lemma rectInt_inv_sub {a : ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ < a.re) (hx₂ : a.re < x₂) (hy₁ : y₁ < a.im) (hy₂ : a.im < y₂) :
    rectInt (fun s => (s - a)⁻¹) x₁ x₂ y₁ y₂ = 2 * π * I := by
  have hA : 0 < a.re - x₁ := by linarith
  have hB : 0 < x₂ - a.re := by linarith
  have hC : 0 < a.im - y₁ := by linarith
  have hD : 0 < y₂ - a.im := by linarith
  have hftc_x : ∀ (c : ℂ) (y : ℝ), (∀ x ∈ uIcc x₁ x₂, 0 < (c * ((x : ℂ) + (y : ℂ) * I - a)).re) →
      ∫ x in x₁..x₂, ((x : ℂ) + (y : ℂ) * I - a)⁻¹ =
        Complex.log (c * ((x₂ : ℂ) + (y : ℂ) * I - a)) - Complex.log (c * ((x₁ : ℂ) + (y : ℂ) * I - a)) := by
    intro c y hpos
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Complex.log (c * ((t : ℂ) + (y : ℂ) * I - a))) (fun x hx => ?_) ?_
    · have h1 : HasDerivAt (fun t : ℝ => c * ((t : ℂ) + (y : ℂ) * I - a)) c x := by
        have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I - a) 1 x := by
          simpa using ((ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)).sub_const a
        simpa using h0.const_mul c
      have h2 := ((Complex.hasDerivAt_log (Or.inl (hpos x hx))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x h1
      change HasDerivAt (fun t : ℝ => Complex.log (c * ((t : ℂ) + (y : ℂ) * I - a)))
        (c * (c * ((x : ℂ) + (y : ℂ) * I - a))⁻¹) x at h2
      have hc0 : c ≠ 0 := fun h0 => by have := hpos x hx; simp [h0] at this
      have hdiv : c * (c * ((x : ℂ) + (y : ℂ) * I - a))⁻¹ = ((x : ℂ) + (y : ℂ) * I - a)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      rwa [hdiv] at h2
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun x hx h0 => ?_)
      have := hpos x hx; rw [h0, mul_zero, zero_re] at this; exact lt_irrefl 0 this
  have hftc_y : ∀ (c : ℂ) (x : ℝ), (∀ y ∈ uIcc y₁ y₂, 0 < (c * ((x : ℂ) + (y : ℂ) * I - a)).re) →
      I * ∫ y in y₁..y₂, ((x : ℂ) + (y : ℂ) * I - a)⁻¹ =
        Complex.log (c * ((x : ℂ) + (y₂ : ℂ) * I - a)) - Complex.log (c * ((x : ℂ) + (y₁ : ℂ) * I - a)) := by
    intro c x hpos
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Complex.log (c * ((x : ℂ) + (t : ℂ) * I - a))) (fun y hy => ?_) ?_
    · have h1 : HasDerivAt (fun t : ℝ => c * ((x : ℂ) + (t : ℂ) * I - a)) (c * I) y := by
        have h0 : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I - a) I y := by
          simpa using (((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)).sub_const a
        simpa using h0.const_mul c
      have h2 := ((Complex.hasDerivAt_log (Or.inl (hpos y hy))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y h1
      change HasDerivAt (fun t : ℝ => Complex.log (c * ((x : ℂ) + (t : ℂ) * I - a)))
        ((c * I) * (c * ((x : ℂ) + (y : ℂ) * I - a))⁻¹) y at h2
      have hc0 : c ≠ 0 := fun h0 => by have := hpos y hy; simp [h0] at this
      have hdiv : c * I * (c * ((x : ℂ) + (y : ℂ) * I - a))⁻¹ = I * ((x : ℂ) + (y : ℂ) * I - a)⁻¹ := by
        rw [mul_inv, mul_comm c I, mul_assoc, ← mul_assoc c, mul_inv_cancel₀ hc0, one_mul]
      rwa [hdiv] at h2
    · refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun y hy h0 => ?_))
      have := hpos y hy; rw [h0, mul_zero, zero_re] at this; exact lt_irrefl 0 this
  have hbot := hftc_x I y₁ (fun x _ => by simp; linarith)
  have htop := hftc_x (-I) y₂ (fun x _ => by simp; linarith)
  have hrgt := hftc_y 1 x₂ (fun y _ => by simp; linarith)
  have hlft := hftc_y (-1) x₁ (fun y _ => by simp; linarith)
  unfold rectInt
  rw [mul_sub, hbot, htop, hrgt, hlft]
  have h1 : Complex.log (1 * ((x₂ : ℂ) + (y₂ : ℂ) * I - a)) - Complex.log (-I * ((x₂ : ℂ) + (y₂ : ℂ) * I - a)) = (π / 2 : ℂ) * I := by
    have e1 : 1 * ((x₂ : ℂ) + (y₂ : ℂ) * I - a) = (((x₂ - a.re : ℝ) : ℂ) + ((y₂ - a.im : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    have e2 : -I * ((x₂ : ℂ) + (y₂ : ℂ) * I - a) = (((y₂ - a.im : ℝ) : ℂ) - ((x₂ - a.re : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [e1, e2]; exact log_sub_log_rot hB hD
  have h2 : Complex.log (-I * ((x₁ : ℂ) + (y₂ : ℂ) * I - a)) - Complex.log (-1 * ((x₁ : ℂ) + (y₂ : ℂ) * I - a)) = (π / 2 : ℂ) * I := by
    have e1 : -I * ((x₁ : ℂ) + (y₂ : ℂ) * I - a) = (((y₂ - a.im : ℝ) : ℂ) + ((a.re - x₁ : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    have e2 : -1 * ((x₁ : ℂ) + (y₂ : ℂ) * I - a) = (((a.re - x₁ : ℝ) : ℂ) - ((y₂ - a.im : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [e1, e2]; exact log_sub_log_rot hD hA
  have h3 : Complex.log (-1 * ((x₁ : ℂ) + (y₁ : ℂ) * I - a)) - Complex.log (I * ((x₁ : ℂ) + (y₁ : ℂ) * I - a)) = (π / 2 : ℂ) * I := by
    have e1 : -1 * ((x₁ : ℂ) + (y₁ : ℂ) * I - a) = (((a.re - x₁ : ℝ) : ℂ) + ((a.im - y₁ : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    have e2 : I * ((x₁ : ℂ) + (y₁ : ℂ) * I - a) = (((a.im - y₁ : ℝ) : ℂ) - ((a.re - x₁ : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [e1, e2]; exact log_sub_log_rot hA hC
  have h4 : Complex.log (I * ((x₂ : ℂ) + (y₁ : ℂ) * I - a)) - Complex.log (1 * ((x₂ : ℂ) + (y₁ : ℂ) * I - a)) = (π / 2 : ℂ) * I := by
    have e1 : I * ((x₂ : ℂ) + (y₁ : ℂ) * I - a) = (((a.im - y₁ : ℝ) : ℂ) + ((x₂ - a.re : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    have e2 : 1 * ((x₂ : ℂ) + (y₁ : ℂ) * I - a) = (((x₂ - a.re : ℝ) : ℂ) - ((a.im - y₁ : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [e1, e2]; exact log_sub_log_rot hC hB
  linear_combination h1 + h2 + h3 + h4

lemma rectInt_entire_div_sub {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ < a.re) (hx₂ : a.re < x₂) (hy₁ : y₁ < a.im) (hy₂ : a.im < y₂) :
    rectInt (fun s => f s / (s - a)) x₁ x₂ y₁ y₂ = 2 * π * I * f a := by
  have hdslope : Differentiable ℂ (dslope f a) := fun z =>
    ((differentiableOn_dslope univ_mem).mpr hf.differentiableOn).differentiableAt (isOpen_univ.mem_nhds (mem_univ z))
  have hne : ∀ s ∈ rectEdge x₁ x₂ y₁ y₂, s ≠ a := fun s hs h0 => by
    subst h0; rcases hs with ⟨_, h | h⟩ | ⟨h | h, _⟩ <;> linarith
  have hcongr : EqOn (fun s => f s / (s - a)) (fun s => f a * (s - a)⁻¹ + dslope f a s) (rectEdge x₁ x₂ y₁ y₂) :=
    fun s hs => by dsimp only; rw [dslope_of_ne f (hne s hs), slope_def_field]; field_simp [sub_ne_zero.mpr (hne s hs)]; ring
  have hc1 : ContinuousOn (fun s => f a * (s - a)⁻¹) (rectEdge x₁ x₂ y₁ y₂) :=
    continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun s hs h0 => hne s hs (sub_eq_zero.mp h0))
  rw [rectInt_congr hcongr, rectInt_add hc1 hdslope.continuous.continuousOn,
    rectInt_const_mul, rectInt_inv_sub hx₁ hx₂ hy₁ hy₂,
    rectInt_eq_zero_of_differentiableOn hdslope.differentiableOn, add_zero, mul_comm]

lemma logDeriv_completedZeta_eq_Xi {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hXi_ne : Xi z ≠ 0) :
    logDeriv completedRiemannZeta z = logDeriv Xi z - 1 / z - 1 / (z - 1) := by
  have hΛ_ne : completedRiemannZeta z ≠ 0 := fun h0 => by
    have := Xi_eq_completedZeta hz0 hz1
    rw [h0, mul_zero] at this; exact hXi_ne this
  have hev : Xi =ᶠ[𝓝 z] fun w => (w * (w - 1)) * completedRiemannZeta w := by
    have hU01 : IsOpen ({(0 : ℂ), 1}ᶜ : Set ℂ) := (isClosed_singleton.union isClosed_singleton).isOpen_compl
    filter_upwards [hU01.mem_nhds (by simp [hz0, hz1])] with w hw
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hw
    exact Xi_eq_completedZeta hw.1 hw.2
  have hld : logDeriv Xi z = logDeriv (fun w => (w * (w - 1)) * completedRiemannZeta w) z := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hp_ne : z * (z - 1) ≠ 0 := mul_ne_zero hz0 (sub_ne_zero.mpr hz1)
  have hdp : HasDerivAt (fun w : ℂ => w * (w - 1)) (2 * z - 1) z := by
    have h1 := (hasDerivAt_id z).fun_mul ((hasDerivAt_id z).sub_const 1)
    simpa only [id, show (1 : ℂ) * (z - 1) + z * 1 = 2 * z - 1 by ring] using h1
  have hld_p : logDeriv (fun w : ℂ => w * (w - 1)) z = 1 / z + 1 / (z - 1) := by
    rw [logDeriv_apply, hdp.deriv]
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    field_simp [hz0, hz1']; ring
  have hmul := logDeriv_mul (f := fun w : ℂ => w * (w - 1)) (g := completedRiemannZeta)
    z hp_ne hΛ_ne hdp.differentiableAt (differentiableAt_completedZeta hz0 hz1)
  rw [hld_p] at hmul
  rw [hld, hmul]; ring

lemma rectInt_completedZeta {f : ℂ → ℂ} (hf : Differentiable ℂ f) {T : ℝ} (hT : 1 < T)
    (hno : ∀ ρ : ℂ, Xi ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T) :
    ∃ S : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ S ↔ Xi ρ = 0 ∧ |ρ.im| < T) ∧
      rectInt (fun s => f s * logDeriv completedRiemannZeta s) (-1) 2 (-T) T =
        2 * π * I * ((∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * f ρ) - f 0 - f 1) := by
  let K : Set ℂ := Icc (-2 : ℝ) 3 ×ℂ Icc (-(T + 1)) (T + 1)
  have hK_cpt : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hfinK : (MeromorphicOn.divisor Xi K).support.Finite :=
    (MeromorphicOn.divisor Xi K).finiteSupport hK_cpt
  let SK : Finset ℂ := hfinK.toFinset
  let D_out : Finset ℝ := (SK.image fun ρ => |ρ.im|).filter (fun d => T < d)
  let F : Finset ℝ := insert (T + 1) D_out
  have hFne : F.Nonempty := Finset.insert_nonempty _ _
  let m : ℝ := F.min' hFne
  have hm_le : m ≤ T + 1 := Finset.min'_le F (T + 1) (Finset.mem_insert_self _ _)
  have hm_gt : T < m := by
    have hmem : m ∈ F := Finset.min'_mem F hFne
    rcases Finset.mem_insert.mp hmem with hT1 | hD
    · rw [hT1]; linarith
    · exact (Finset.mem_filter.mp hD).2
  let T' : ℝ := (T + m) / 2
  have hT_lt : T < T' := by dsimp [T']; linarith
  have hT'_lt : T' < m := by dsimp [T']; linarith
  have hT'_le : T' ≤ T + 1 := by dsimp [T']; linarith
  let U : Set ℂ := Ioo (-2 : ℝ) 3 ×ℂ Ioo (-T') T'
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hU_sub_K : U ⊆ K := fun z hz => ⟨Ioo_subset_Icc_self hz.1,
    ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hfinU : (MeromorphicOn.divisor Xi U).support.Finite :=
    hfinK.subset fun u hu => by
      rw [Function.mem_support, divisor_Xi_ne_zero_iff] at hu ⊢
      exact ⟨hU_sub_K hu.1, hu.2⟩
  let S : Finset ℂ := hfinU.toFinset
  have hS_spec : ∀ ρ : ℂ, ρ ∈ S ↔ Xi ρ = 0 ∧ |ρ.im| < T := fun ρ => by
    rw [Finite.mem_toFinset, Function.mem_support, divisor_Xi_ne_zero_iff]
    constructor
    · rintro ⟨hU, h0⟩
      refine ⟨h0, ?_⟩
      by_contra hge
      push Not at hge
      have hne_T : |ρ.im| ≠ T := fun heq => by
        rcases eq_or_eq_neg_of_abs_eq heq with h1 | h2
        · exact (hno ρ h0).1 h1
        · exact (hno ρ h0).2 h2
      have hgt : T < |ρ.im| := lt_of_le_of_ne hge hne_T.symm
      have hρSK : ρ ∈ SK := hfinK.mem_toFinset.mpr (Function.mem_support.mpr
        (divisor_Xi_ne_zero_iff.mpr ⟨hU_sub_K hU, h0⟩))
      have hle : m ≤ |ρ.im| := Finset.min'_le F _ (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hρSK, hgt⟩))
      have habs_lt : |ρ.im| < T' := abs_lt.mpr hU.2
      linarith
    · rintro ⟨h0, hlt⟩
      have hstrip := (Xi_eq_zero_iff ρ).mp h0
      exact ⟨⟨⟨by linarith [hstrip.1], by linarith [hstrip.2.1]⟩,
        ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩⟩, h0⟩
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := extract_zeros_Xi_on_open hU_open hfinU
  have hrect_sub : uIcc (-1 : ℝ) 2 ×ℂ uIcc (-T) T ⊆ U := fun z ⟨hre, him⟩ => by
    rw [uIcc_of_le (by norm_num)] at hre
    rw [uIcc_of_le (by linarith)] at him
    exact ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩, ⟨by linarith [him.1], by linarith [him.2]⟩⟩
  have hlogg_diff : DifferentiableOn ℂ (fun s => f s * logDeriv g s) (uIcc (-1 : ℝ) 2 ×ℂ uIcc (-T) T) := fun z hz => by
    have hzU := hrect_sub hz
    have hg1 : DifferentiableAt ℂ g z := (hg_an z hzU).differentiableAt
    have hg2 : DifferentiableAt ℂ (deriv g) z := (hg_an.deriv z hzU).differentiableAt
    exact ((hf z).mul (hg2.div hg1 (hg_ne z hzU))).differentiableWithinAt
  have hlogg_zero : rectInt (fun s => f s * logDeriv g s) (-1) 2 (-T) T = 0 :=
    rectInt_eq_zero_of_differentiableOn hlogg_diff
  have hlogXi_eq : ∀ z ∈ U, Xi z ≠ 0 →
      f z * logDeriv Xi z = (∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * (f z / (z - ρ))) + f z * logDeriv g z := by
    intro z hzU hz_ne
    have hzr_ne : ∀ ρ ∈ S, z - ρ ≠ 0 := fun ρ hρ h0 => by
      have : z = ρ := sub_eq_zero.mp h0
      rw [this] at hz_ne; exact hz_ne ((hS_spec ρ).mp hρ).1
    have hev : Xi =ᶠ[𝓝 z] fun w => (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) * g w := by
      filter_upwards [hU_open.mem_nhds hzU] with w hw
      exact hg_eq w hw
    have hld_eq : logDeriv Xi z = logDeriv (fun w => (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) * g w) z := by
      rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    have hP_ne : (∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt Xi ρ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hzr_ne ρ hρ)
    have hP_diff : DifferentiableAt ℂ (fun w => ∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) z :=
      DifferentiableAt.fun_finsetProd fun ρ _ => ((differentiableAt_id.sub_const ρ).pow _)
    rw [hld_eq, logDeriv_mul z hP_ne (hg_ne z hzU) hP_diff (hg_an z hzU).differentiableAt,
      show logDeriv (fun w => ∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) z =
          ∑ ρ ∈ S, logDeriv (fun w => (w - ρ) ^ analyticOrderNatAt Xi ρ) z from
        logDeriv_finset_prod S (fun ρ _ => (differentiableAt_id.sub_const ρ).pow _)
          (fun ρ hρ => pow_ne_zero _ (hzr_ne ρ hρ)),
      mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hd : HasDerivAt (fun w : ℂ => (w - ρ) ^ analyticOrderNatAt Xi ρ)
        ((analyticOrderNatAt Xi ρ : ℂ) * (z - ρ) ^ (analyticOrderNatAt Xi ρ - 1)) z := by
      simpa using ((hasDerivAt_id z).sub_const ρ).fun_pow (analyticOrderNatAt Xi ρ)
    rw [logDeriv_apply, hd.deriv]
    cases hm : analyticOrderNatAt Xi ρ with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one, pow_succ]
      have hne := hzr_ne ρ hρ
      have hpk : (z - ρ) ^ k ≠ 0 := pow_ne_zero k hne
      field_simp [hne, hpk]
  let E := rectEdge (-1) 2 (-T) T
  have hER : E ⊆ uIcc (-1 : ℝ) 2 ×ℂ uIcc (-T) T := fun z hz => by
    rcases hz with ⟨hx, h | h⟩ | ⟨h | h, hy⟩
    · exact ⟨hx, by simp only [mem_preimage, h]; exact left_mem_uIcc⟩
    · exact ⟨hx, by simp only [mem_preimage, h]; exact right_mem_uIcc⟩
    · exact ⟨by simp only [mem_preimage, h]; exact left_mem_uIcc, hy⟩
    · exact ⟨by simp only [mem_preimage, h]; exact right_mem_uIcc, hy⟩
  have hcongr : EqOn (fun z => f z * logDeriv completedRiemannZeta z)
      (fun z => (∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * (f z / (z - ρ))) + f z * logDeriv g z -
        f z / (z - 0) - f z / (z - 1)) E := fun z hz => by
    have h0 : z ≠ 0 := fun h => by subst h; rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩ <;> (simp at h; try linarith)
    have h1 : z ≠ 1 := fun h => by subst h; rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩ <;> (simp at h; try linarith)
    have hXi : Xi z ≠ 0 := fun hXi => by
      have hst := (Xi_eq_zero_iff z).mp hXi
      rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩
      · exact (hno z hXi).2 h
      · exact (hno z hXi).1 h
      · linarith [hst.1]
      · linarith [hst.2.1]
    dsimp only
    rw [logDeriv_completedZeta_eq_Xi h0 h1 hXi,
      show f z * (logDeriv Xi z - 1 / z - 1 / (z - 1)) = f z * logDeriv Xi z - f z / (z - 0) - f z / (z - 1) by simp [sub_zero]; ring,
      hlogXi_eq z (hrect_sub (hER hz)) hXi]
  have hS_in : ∀ ρ ∈ S, -1 < ρ.re ∧ ρ.re < 2 ∧ -T < ρ.im ∧ ρ.im < T := fun ρ hρ => by
    obtain ⟨h0, hlt⟩ := (hS_spec ρ).mp hρ
    have hst := (Xi_eq_zero_iff ρ).mp h0
    exact ⟨by linarith [hst.1], by linarith [hst.2.1], (abs_lt.mp hlt).1, (abs_lt.mp hlt).2⟩
  have hcpole : ∀ a : ℂ, -1 < a.re → a.re < 2 → -T < a.im → a.im < T →
      ContinuousOn (fun z => f z / (z - a)) E := fun a ha1 ha2 ha3 ha4 =>
    hf.continuous.continuousOn.div (by fun_prop) fun z hz h0 => by
      have hza := sub_eq_zero.mp h0; subst hza
      rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩ <;> linarith
  have hcS : ∀ ρ ∈ S, ContinuousOn (fun z => (analyticOrderNatAt Xi ρ : ℂ) * (f z / (z - ρ))) E := fun ρ hρ =>
    by obtain ⟨a1, a2, a3, a4⟩ := hS_in ρ hρ; exact continuousOn_const.mul (hcpole ρ a1 a2 a3 a4)
  have hc0 := hcpole 0 (by simp) (by simp) (by simp; linarith) (by simp; linarith)
  have hc1 := hcpole 1 (by simp) (by simp) (by simp; linarith) (by simp; linarith)
  have hcG : ContinuousOn (fun z => f z * logDeriv g z) E := hlogg_diff.continuousOn.mono hER
  have hcSsum : ContinuousOn (fun z => ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * (f z / (z - ρ))) E :=
    continuousOn_finsetSum S hcS
  have hc12 : ContinuousOn (fun z => (∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * (f z / (z - ρ))) + f z * logDeriv g z) E :=
    hcSsum.add hcG
  have hc120 : ContinuousOn (fun z => (∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * (f z / (z - ρ))) + f z * logDeriv g z - f z / (z - 0)) E :=
    hc12.sub hc0
  refine ⟨S, hS_spec, ?_⟩
  rw [rectInt_congr hcongr, rectInt_sub hc120 hc1, rectInt_sub hc12 hc0, rectInt_add hcSsum hcG,
    rectInt_finset_sum S hcS, hlogg_zero, add_zero,
    rectInt_entire_div_sub hf (by simp) (by simp) (by simp; linarith) (by simp; linarith),
    rectInt_entire_div_sub hf (by simp) (by simp) (by simp; linarith) (by simp; linarith)]
  have hS_res : ∑ ρ ∈ S, rectInt (fun z => (analyticOrderNatAt Xi ρ : ℂ) * (f z / (z - ρ))) (-1) 2 (-T) T =
      2 * π * I * ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * f ρ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨a1, a2, a3, a4⟩ := hS_in ρ hρ
    rw [rectInt_const_mul, rectInt_entire_div_sub hf a1 a2 a3 a4]; ring
  rw [hS_res]; ring

lemma logDeriv_completedZeta_one_sub {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    logDeriv completedRiemannZeta (1 - s) = -logDeriv completedRiemannZeta s := by
  have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have h1s1 : 1 - s ≠ 1 := fun h => hs0 (by linear_combination -h)
  have hd : HasDerivAt (completedRiemannZeta ∘ fun w : ℂ => 1 - w)
      (-deriv completedRiemannZeta (1 - s)) s := by
    have h1 := (differentiableAt_completedZeta h1s0 h1s1).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => 1 - w) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    simpa using h1.comp s h2
  have heq : (completedRiemannZeta ∘ fun w : ℂ => 1 - w) = completedRiemannZeta :=
    funext completedRiemannZeta_one_sub
  rw [heq] at hd
  have hder : deriv completedRiemannZeta (1 - s) = -deriv completedRiemannZeta s := by
    linear_combination hd.deriv
  rw [logDeriv_apply, logDeriv_apply, completedRiemannZeta_one_sub, hder, neg_div]


def MDecay4 (k : ℝ → ℂ) : Prop :=
  ∀ a b : ℝ, ∃ C > 0, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖M k s‖ ≤ C / (1 + |s.im|) ^ 4

lemma MDecay4_refl {k : ℝ → ℂ} (hdec : MDecay4 k) : MDecay4 (fun u => k (-u)) := fun a b => by
  obtain ⟨C, hC, hbd⟩ := hdec (1 - b) (1 - a)
  refine ⟨C, hC, fun s hsa hsb => ?_⟩
  rw [← M_refl]
  simpa using hbd (1 - s) (by simp; linarith) (by simp; linarith)

abbrev ZetaZeros : Set ℂ := {s : ℂ | riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}

lemma summable_zero_sum {k : ℝ → ℂ} (hdec4 : MDecay4 k) :
    Summable (fun ρ : ZetaZeros => (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ)) := by
  obtain ⟨C_M, hC_M, hdec⟩ := hdec4 0 1
  obtain ⟨C_N, hC_N, hcnt⟩ := Xi_zero_count_ball
  refine Summable.of_norm ?_
  have hband : ∀ m : ℤ, ∃ F : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ F ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧ (m : ℝ) ≤ ρ.im ∧ ρ.im < (m : ℝ) + 1) ∧
      ∑ ρ ∈ F, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ C_N * (|(m : ℝ)| + 2) := by
    intro m
    set B : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 ∧ (m : ℝ) ≤ s.im ∧ s.im < (m : ℝ) + 1}
    have hsub : B ⊆ (MeromorphicOn.divisor Xi (closedBall (3 + (m : ℂ) * I) (11 / 2))).support := by
      intro ρ ⟨h1, h2, h3, h4, h5⟩
      rw [Function.mem_support, divisor_Xi_ne_zero_iff]
      refine ⟨?_, (Xi_eq_zero_iff ρ).mpr ⟨h1, h2, h3⟩⟩
      rw [mem_closedBall, dist_eq_norm]
      have htri := norm_le_abs_re_add_abs_im (ρ - (3 + (m : ℂ) * I))
      have hre : (ρ - (3 + (m : ℂ) * I)).re = ρ.re - 3 := by simp
      have him : (ρ - (3 + (m : ℂ) * I)).im = ρ.im - m := by simp
      rw [hre, him] at htri
      have h1' : |ρ.re - 3| ≤ 3 := by rw [abs_le]; constructor <;> linarith
      have h2' : |ρ.im - m| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      linarith
    have hSfin := (MeromorphicOn.divisor Xi (closedBall (3 + (m : ℂ) * I) (11 / 2))).finiteSupport
      (isCompact_closedBall _ _)
    have hBfin : B.Finite := hSfin.subset hsub
    refine ⟨hBfin.toFinset, fun ρ => hBfin.mem_toFinset, ?_⟩
    have hsub_fin : hBfin.toFinset ⊆ hSfin.toFinset := fun ρ hρ =>
      hSfin.mem_toFinset.mpr (hsub (hBfin.mem_toFinset.mp hρ))
    have hsum1 : (∑ ρ ∈ hBfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) =
        ∑ ρ ∈ hBfin.toFinset, (analyticOrderNatAt Xi ρ : ℝ) := by
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hρB := hBfin.mem_toFinset.mp hρ
      rw [analyticOrderNatAt_Xi_eq hρB.1 hρB.2.1]
    rw [hsum1]
    have hsum2 : (∑ ρ ∈ hBfin.toFinset, (analyticOrderNatAt Xi ρ : ℝ)) ≤
        ∑ ρ ∈ hSfin.toFinset, (analyticOrderNatAt Xi ρ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun _ _ _ => Nat.cast_nonneg _
    have hsum3 : (∑ ρ ∈ hSfin.toFinset, (analyticOrderNatAt Xi ρ : ℝ)) =
        (∑ᶠ u, MeromorphicOn.divisor Xi (closedBall (3 + (m : ℂ) * I) (11 / 2)) u : ℝ) := by
      have hsupp_sub : Function.support (fun u => ((MeromorphicOn.divisor Xi (closedBall (3 + (m : ℂ) * I) (11 / 2)) u : ℤ) : ℝ)) ⊆ hSfin.toFinset := by
        intro u hu
        rw [Function.mem_support, Int.cast_ne_zero] at hu
        exact hSfin.mem_toFinset.mpr (Function.mem_support.mpr hu)
      rw [finsum_eq_sum_of_support_subset _ hsupp_sub]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hρm : ρ ∈ closedBall (3 + (m : ℂ) * I) (11 / 2) :=
        (divisor_Xi_ne_zero_iff.mp (Function.mem_support.mp (hSfin.mem_toFinset.mp hρ))).1
      rw [divisor_Xi_eq hρm]; norm_cast
    have hcm := hcnt (m : ℝ)
    rw [ofReal_intCast] at hcm
    linarith
  choose Bm hBm_spec hBm_bd using hband
  have hZ_sum : Summable (fun m : ℤ => C_M * C_N * ((|(m : ℝ)| + 2) / (1 + max 0 (|(m : ℝ)| - 1)) ^ 4)) := by
    have hnat : Summable (fun n : ℕ => ((n : ℝ) + 2) / (1 + max 0 ((n : ℝ) - 1)) ^ 4) := by
      have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
        have := (summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective Nat.succ_injective
        exact this.congr fun n => by simp [Nat.cast_add, Nat.cast_one]
      refine (h2.mul_left 32).of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      have hbase : ((n : ℝ) + 1) / 2 ≤ 1 + max 0 ((n : ℝ) - 1) := by
        rcases le_or_gt (n : ℝ) 1 with hn | hn
        · linarith [le_max_left (0 : ℝ) ((n : ℝ) - 1)]
        · linarith [le_max_right (0 : ℝ) ((n : ℝ) - 1)]
      have hpow4 : (((n : ℝ) + 1) / 2) ^ 4 ≤ (1 + max 0 ((n : ℝ) - 1)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hbase 4
      have hinv : ((n : ℝ) + 1) ^ (-2 : ℝ) = 1 / ((n : ℝ) + 1) ^ 2 := by
        rw [rpow_neg (by positivity), one_div]; simp
      rw [hinv]
      calc ((n : ℝ) + 2) / (1 + max 0 ((n : ℝ) - 1)) ^ 4
          ≤ ((n : ℝ) + 2) / (((n : ℝ) + 1) / 2) ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow4
        _ = 16 * ((n : ℝ) + 2) / ((n : ℝ) + 1) ^ 4 := by field_simp; ring
        _ ≤ 32 * (1 / ((n : ℝ) + 1) ^ 2) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have hlin : 16 * ((n : ℝ) + 2) ≤ 32 * ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
            have hmul := mul_le_mul_of_nonneg_right hlin (sq_nonneg ((n : ℝ) + 1))
            linarith [show 32 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 = 32 * ((n : ℝ) + 1) ^ 4 by ring]
    refine (summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩).mul_left (C_M * C_N)
    · exact hnat.congr fun n => by simp
    · exact hnat.congr fun n => by simp
  refine summable_of_sum_le (fun _ => norm_nonneg _) (c := ∑' m : ℤ, C_M * C_N * ((|(m : ℝ)| + 2) / (1 + max 0 (|(m : ℝ)| - 1)) ^ 4)) fun F => ?_
  let M_set : Finset ℤ := F.image fun ρ : ZetaZeros => ⌊(ρ : ℂ).im⌋
  have hF_split : ∑ ρ ∈ F, ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ)‖ ≤
      ∑ m ∈ M_set, C_M * C_N * ((|(m : ℝ)| + 2) / (1 + max 0 (|(m : ℝ)| - 1)) ^ 4) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ : ZetaZeros => ⌊(ρ : ℂ).im⌋) (t := M_set)
      (fun ρ hρ => Finset.mem_image_of_mem _ hρ)]
    refine Finset.sum_le_sum fun m _ => ?_
    let Fm := F.filter fun ρ : ZetaZeros => ⌊(ρ : ℂ).im⌋ = m
    have hterm : ∀ ρ ∈ Fm, ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ)‖ ≤
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (C_M / (1 + max 0 (|(m : ℝ)| - 1)) ^ 4) := fun ρ hρ => by
      rw [norm_mul, Complex.norm_natCast]
      have hfl : ⌊(ρ : ℂ).im⌋ = m := (Finset.mem_filter.mp hρ).2
      have hlo : (m : ℝ) ≤ (ρ : ℂ).im := by rw [← hfl]; exact Int.floor_le _
      have hhi : (ρ : ℂ).im < (m : ℝ) + 1 := by rw [← hfl]; exact Int.lt_floor_add_one _
      have habs : max 0 (|(m : ℝ)| - 1) ≤ |(ρ : ℂ).im| := by
        refine max_le (abs_nonneg _) ?_
        have := abs_sub_abs_le_abs_sub (m : ℝ) (ρ : ℂ).im
        have hd : |(m : ℝ) - (ρ : ℂ).im| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        linarith
      refine mul_le_mul_of_nonneg_left ((hdec (ρ : ℂ) ρ.2.2.1.le ρ.2.2.2.le).trans ?_) (Nat.cast_nonneg _)
      exact div_le_div_of_nonneg_left hC_M.le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 4)
    have hFm_sub : Fm.image Subtype.val ⊆ Bm m := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨ρ, hρ, rfl⟩
      have hfl : ⌊(ρ : ℂ).im⌋ = m := (Finset.mem_filter.mp hρ).2
      exact (hBm_spec m _).mpr ⟨ρ.2.2.1, ρ.2.2.2, ρ.2.1, by rw [← hfl]; exact Int.floor_le _, by rw [← hfl]; exact Int.lt_floor_add_one _⟩
    have hcnt_m : ∑ ρ ∈ Fm, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤ C_N * (|(m : ℝ)| + 2) := by
      have hinj : Set.InjOn (Subtype.val : ZetaZeros → ℂ) Fm := fun _ _ _ _ h => Subtype.ext h
      rw [← Finset.sum_image (f := fun z : ℂ => (analyticOrderNatAt riemannZeta z : ℝ)) (g := Subtype.val) hinj]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hFm_sub fun _ _ _ => Nat.cast_nonneg _).trans (hBm_bd m)
    calc ∑ ρ ∈ Fm, ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ)‖
        ≤ ∑ ρ ∈ Fm, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (C_M / (1 + max 0 (|(m : ℝ)| - 1)) ^ 4) :=
          Finset.sum_le_sum hterm
      _ = (∑ ρ ∈ Fm, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) * (C_M / (1 + max 0 (|(m : ℝ)| - 1)) ^ 4) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (C_N * (|(m : ℝ)| + 2)) * (C_M / (1 + max 0 (|(m : ℝ)| - 1)) ^ 4) :=
          mul_le_mul_of_nonneg_right hcnt_m (by positivity)
      _ = C_M * C_N * ((|(m : ℝ)| + 2) / (1 + max 0 (|(m : ℝ)| - 1)) ^ 4) := by ring
  exact hF_split.trans (hZ_sum.sum_le_tsum M_set fun m _ => by positivity)

lemma explicit_formula_contour {k : ℝ → ℂ} (hk : Continuous k) (hsupp : HasCompactSupport k) (hdec4 : MDecay4 k)
    (hΛ_int : Integrable (fun t : ℝ =>
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv completedRiemannZeta ((2 : ℂ) + (t : ℂ) * I))) :
    (∑' ρ : ZetaZeros, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ)) =
      M k 0 + M k 1 +
        (1 / (2 * π : ℂ)) * ∫ t : ℝ,
          (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
            logDeriv completedRiemannZeta ((2 : ℂ) + (t : ℂ) * I) := by
  obtain ⟨C_M, hC_M, hdec⟩ := hdec4 (-1) 2
  obtain ⟨C_H, hC_H, hlines⟩ := exists_good_horizontal_lines
  have hlines' : ∀ n : ℕ, ∃ T : ℝ, ((n + 2 : ℕ) : ℝ) < T ∧ T < ((n + 2 : ℕ) : ℝ) + 1 ∧
      (∀ ρ : ℂ, Xi ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T) ∧
      (∀ σ ∈ Icc (-1 : ℝ) 2,
        ‖logDeriv Xi ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C_H * (((n + 2 : ℕ) : ℝ) + 2) ^ 2 ∧
        ‖logDeriv Xi ((σ : ℂ) - (T : ℂ) * I)‖ ≤ C_H * (((n + 2 : ℕ) : ℝ) + 2) ^ 2) :=
    fun n => hlines (n + 2) (by omega)
  choose T hT_lo hT_hi hT_no hT_bd using hlines'
  have hT_gt1 : ∀ n : ℕ, 1 < T n := fun n => by have := hT_lo n; push_cast at this; linarith
  have hT_top : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => (hT_lo n).le) (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hrect_n : ∀ n : ℕ, ∃ S : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ S ↔ Xi ρ = 0 ∧ |ρ.im| < T n) ∧
      rectInt (fun s => M k s * logDeriv completedRiemannZeta s) (-1) 2 (-T n) (T n) =
        2 * π * I * ((∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * M k ρ) - M k 0 - M k 1) :=
    fun n => rectInt_completedZeta (differentiable_M hk hsupp) (hT_gt1 n) (hT_no n)
  choose Sn hSn_spec hSn_eq using hrect_n
  -- 1. Zero sums converge to tsum over ZetaZeros
  have hzero_tend : Tendsto (fun n : ℕ => ∑ ρ ∈ Sn n, (analyticOrderNatAt Xi ρ : ℂ) * M k ρ) atTop
      (𝓝 (∑' ρ : ZetaZeros, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ))) := by
    have hsum := summable_zero_sum hdec4
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hsum.hasSum) ε hε
    have hbound_F : ∃ R : ℝ, ∀ ρ ∈ F, |(ρ : ℂ).im| < R := by
      refine ⟨(∑ ρ ∈ F, |(ρ : ℂ).im|) + 1, fun ρ hρ => ?_⟩
      have hle : |(ρ : ℂ).im| ≤ ∑ ρ' ∈ F, |(ρ' : ℂ).im| :=
        Finset.single_le_sum (f := fun ρ' : ZetaZeros => |(ρ' : ℂ).im|) (fun _ _ => abs_nonneg _) hρ
      linarith
    obtain ⟨R, hR⟩ := hbound_F
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp hT_top) R)
    refine ⟨N, fun n hn => ?_⟩
    let emb : {x // x ∈ Sn n} ↪ ZetaZeros :=
      ⟨fun x => ⟨x.1, let h := (Xi_eq_zero_iff x.1).mp ((hSn_spec n x.1).mp x.2).1; ⟨h.2.2, h.1, h.2.1⟩⟩,
       fun a b h => Subtype.ext (congrArg (fun z : ZetaZeros => (z : ℂ)) h)⟩
    let Fn : Finset ZetaZeros := (Sn n).attach.map emb
    have hF_sub : F ⊆ Fn := fun ρ hρ => by
      simp only [Fn, emb, Finset.mem_map, Finset.mem_attach, true_and]
      have hρS : (ρ : ℂ) ∈ Sn n := (hSn_spec n (ρ : ℂ)).mpr
        ⟨(Xi_eq_zero_iff (ρ : ℂ)).mpr ⟨ρ.2.2.1, ρ.2.2.2, ρ.2.1⟩, lt_of_lt_of_le (hR ρ hρ) (hN n hn)⟩
      exact ⟨⟨ρ, hρS⟩, rfl⟩
    have hsum_eq : ∑ ρ ∈ Sn n, (analyticOrderNatAt Xi ρ : ℂ) * M k ρ =
        ∑ ρ ∈ Fn, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ) := by
      rw [Finset.sum_map, ← Finset.sum_attach (Sn n)]
      refine Finset.sum_congr rfl fun ⟨ρ, hρ⟩ _ => ?_
      have hst := (Xi_eq_zero_iff ρ).mp ((hSn_spec n ρ).mp hρ).1
      rw [analyticOrderNatAt_Xi_eq hst.1 hst.2.1]; rfl
    rw [hsum_eq]
    exact hF Fn hF_sub
  -- 2. Horizontal edges tend to 0
  have hhoriz_tend : Tendsto (fun n : ℕ =>
      (∫ x in (-1 : ℝ)..2, M k ((x : ℂ) + ((-T n : ℝ) : ℂ) * I) * logDeriv completedRiemannZeta ((x : ℂ) + ((-T n : ℝ) : ℂ) * I)) -
      (∫ x in (-1 : ℝ)..2, M k ((x : ℂ) + ((T n : ℝ) : ℂ) * I) * logDeriv completedRiemannZeta ((x : ℂ) + ((T n : ℝ) : ℂ) * I)))
      atTop (𝓝 0) := by
    have hedge_bound : ∀ n : ℕ, ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        ‖∫ x in (-1 : ℝ)..2, M k ((x : ℂ) + ((sgn * T n : ℝ) : ℂ) * I) *
            logDeriv completedRiemannZeta ((x : ℂ) + ((sgn * T n : ℝ) : ℂ) * I)‖ ≤
          12 * C_M * (C_H + 2) / ((n : ℝ) + 2) ^ 2 := fun n sgn hsgn => by
      have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hTn_ge : ((n : ℝ) + 2) < T n := by have := hT_lo n; push_cast at this; linarith
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * C_M * (C_H + 2) / ((n : ℝ) + 2) ^ 2) fun x hx => ?_).trans ?_
      · rw [uIoc_of_le (by norm_num)] at hx
        let z : ℂ := (x : ℂ) + ((sgn * T n : ℝ) : ℂ) * I
        have hz_im : z.im = sgn * T n := by simp [z]
        have hz_re : z.re = x := by simp [z]
        have hz_im_abs : |z.im| = T n := by rw [hz_im, abs_mul, habs_sgn, one_mul, abs_of_pos (by linarith)]
        have hM_bd : ‖M k z‖ ≤ C_M / ((n : ℝ) + 2) ^ 4 := by
          have h1 := hdec z (by rw [hz_re]; exact hx.1.le) (by rw [hz_re]; exact hx.2)
          rw [hz_im_abs] at h1
          exact h1.trans (div_le_div_of_nonneg_left hC_M.le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 4))
        have hz0 : z ≠ 0 := fun h => by
          have := congrArg im h; rw [hz_im] at this; rcases hsgn with rfl | rfl <;> (simp at this; linarith)
        have hz1 : z ≠ 1 := fun h => by
          have := congrArg im h; rw [hz_im] at this; rcases hsgn with rfl | rfl <;> (simp at this; linarith)
        have hzXi : Xi z ≠ 0 := fun h => by
          rcases hsgn with rfl | rfl
          · exact (hT_no n z h).1 (by simp [z])
          · exact (hT_no n z h).2 (by simp [z])
        have hld_Λ := logDeriv_completedZeta_eq_Xi hz0 hz1 hzXi
        have hld_Xi_bd : ‖logDeriv Xi z‖ ≤ C_H * ((n : ℝ) + 4) ^ 2 := by
          have hb := hT_bd n x ⟨hx.1.le, hx.2⟩
          rcases hsgn with rfl | rfl
          · simpa [z, Nat.cast_add, Nat.cast_ofNat, show (n : ℝ) + 2 + 2 = (n : ℝ) + 4 by ring] using hb.1
          · have hzeq : z = (x : ℂ) - (T n : ℂ) * I := by simp [z]; ring
            rw [hzeq]
            simpa [Nat.cast_add, Nat.cast_ofNat, show (n : ℝ) + 2 + 2 = (n : ℝ) + 4 by ring] using hb.2
        have hz_ge : (1 : ℝ) ≤ ‖z‖ := by
          have := abs_im_le_norm z; rw [hz_im_abs] at this; linarith
        have hz1_ge : (1 : ℝ) ≤ ‖z - 1‖ := by
          have := abs_im_le_norm (z - 1)
          simp [hz_im] at this
          rw [habs_sgn, one_mul, abs_of_pos (by linarith)] at this; linarith
        have hΛ_bd : ‖logDeriv completedRiemannZeta z‖ ≤ 4 * (C_H + 2) * ((n : ℝ) + 2) ^ 2 := by
          rw [hld_Λ]
          have h1 : ‖1 / z‖ ≤ 1 := by rw [norm_div, norm_one]; exact div_le_one_of_le₀ hz_ge (norm_nonneg _)
          have h2 : ‖1 / (z - 1)‖ ≤ 1 := by rw [norm_div, norm_one]; exact div_le_one_of_le₀ hz1_ge (norm_nonneg _)
          have htri : ‖logDeriv Xi z - 1 / z - 1 / (z - 1)‖ ≤ ‖logDeriv Xi z‖ + ‖1 / z‖ + ‖1 / (z - 1)‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          have h4sq : ((n : ℝ) + 4) ^ 2 ≤ 4 * ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have h1sq : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        rw [norm_mul]
        calc ‖M k z‖ * ‖logDeriv completedRiemannZeta z‖
            ≤ (C_M / ((n : ℝ) + 2) ^ 4) * (4 * (C_H + 2) * ((n : ℝ) + 2) ^ 2) :=
              mul_le_mul hM_bd hΛ_bd (norm_nonneg _) (by positivity)
          _ = 4 * C_M * (C_H + 2) / ((n : ℝ) + 2) ^ 2 := by
              have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
              field_simp [hne]
      · rw [show |(2 : ℝ) - (-1 : ℝ)| = 3 by norm_num]; ring_nf; exact le_rfl
    have hinv_tend : Tendsto (fun n : ℕ => 24 * C_M * (C_H + 2) / ((n : ℝ) + 2) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.div_atTop h1
    refine squeeze_zero_norm (fun n => ?_) hinv_tend
    have hb1 := hedge_bound n (-1) (Or.inr rfl)
    have hb2 := hedge_bound n 1 (Or.inl rfl)
    simp only [neg_one_mul, one_mul] at hb1 hb2
    calc ‖(∫ x in (-1 : ℝ)..2, M k ((x : ℂ) + ((-T n : ℝ) : ℂ) * I) * logDeriv completedRiemannZeta ((x : ℂ) + ((-T n : ℝ) : ℂ) * I)) -
            (∫ x in (-1 : ℝ)..2, M k ((x : ℂ) + ((T n : ℝ) : ℂ) * I) * logDeriv completedRiemannZeta ((x : ℂ) + ((T n : ℝ) : ℂ) * I))‖
        ≤ ‖∫ x in (-1 : ℝ)..2, M k ((x : ℂ) + ((-T n : ℝ) : ℂ) * I) * logDeriv completedRiemannZeta ((x : ℂ) + ((-T n : ℝ) : ℂ) * I)‖ +
          ‖∫ x in (-1 : ℝ)..2, M k ((x : ℂ) + ((T n : ℝ) : ℂ) * I) * logDeriv completedRiemannZeta ((x : ℂ) + ((T n : ℝ) : ℂ) * I)‖ :=
          norm_sub_le _ _
      _ ≤ 12 * C_M * (C_H + 2) / ((n : ℝ) + 2) ^ 2 + 12 * C_M * (C_H + 2) / ((n : ℝ) + 2) ^ 2 := by
          linarith
      _ = 24 * C_M * (C_H + 2) / ((n : ℝ) + 2) ^ 2 := by ring
  -- 3. Vertical edges combine via functional equation and converge to the full line integral
  have hΛd : Continuous (fun y : ℝ => logDeriv completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I)) := by
    have hopen : IsOpen ({(0 : ℂ), 1}ᶜ : Set ℂ) := (isClosed_singleton.union isClosed_singleton).isOpen_compl
    have hΛ_an : AnalyticOnNhd ℂ completedRiemannZeta ({(0 : ℂ), 1}ᶜ : Set ℂ) :=
      DifferentiableOn.analyticOnNhd (fun z hz => by
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
        exact (differentiableAt_completedZeta hz.1 hz.2).differentiableWithinAt) hopen
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hmem : (2 : ℂ) + (y : ℂ) * I ∈ ({(0 : ℂ), 1}ᶜ : Set ℂ) := by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h => by have := congrArg re h; simp at this, fun h => by have := congrArg re h; simp at this⟩
    have hne : completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I) ≠ 0 := fun h0 => by
      have := Xi_eq_completedZeta (s := (2 : ℂ) + (y : ℂ) * I)
        (fun h => by have := congrArg re h; simp at this) (fun h => by have := congrArg re h; simp at this)
      rw [h0, mul_zero] at this
      exact Xi_ne_zero_of_one_le_re (by simp) this
    have hc_ld : ContinuousAt (logDeriv completedRiemannZeta) ((2 : ℂ) + (y : ℂ) * I) :=
      ((hΛ_an.deriv _ hmem).continuousAt).div (hΛ_an _ hmem).continuousAt hne
    exact hc_ld.comp (f := fun t : ℝ => (2 : ℂ) + (t : ℂ) * I) (by fun_prop)
  have hvert_eq : ∀ n : ℕ,
      (∫ y in (-T n)..(T n), M k ((2 : ℂ) + (y : ℂ) * I) * logDeriv completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I)) -
      (∫ y in (-T n)..(T n), M k ((-1 : ℂ) + (y : ℂ) * I) * logDeriv completedRiemannZeta ((-1 : ℂ) + (y : ℂ) * I)) =
      ∫ y in (-T n)..(T n), (M k ((2 : ℂ) + (y : ℂ) * I) + M k ((-1 : ℂ) - (y : ℂ) * I)) *
        logDeriv completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I) := fun n => by
    have hleft_refl : (∫ y in (-T n)..(T n), M k ((-1 : ℂ) + (y : ℂ) * I) *
        logDeriv completedRiemannZeta ((-1 : ℂ) + (y : ℂ) * I)) =
        -(∫ y in (-T n)..(T n), M k ((-1 : ℂ) - (y : ℂ) * I) *
          logDeriv completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I)) := by
      rw [← intervalIntegral.integral_neg]
      have hsub := intervalIntegral.integral_comp_neg (a := -T n) (b := T n)
        (fun y => -(M k ((-1 : ℂ) - (y : ℂ) * I) * logDeriv completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I)))
      rw [neg_neg] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have h1 : (1 : ℂ) - ((2 : ℂ) - (y : ℂ) * I) = (-1 : ℂ) + (y : ℂ) * I := by ring
      have hs0 : (2 : ℂ) - (y : ℂ) * I ≠ 0 := fun h => by have := congrArg re h; simp at this
      have hs1 : (2 : ℂ) - (y : ℂ) * I ≠ 1 := fun h => by have := congrArg re h; simp at this
      have hld := logDeriv_completedZeta_one_sub hs0 hs1
      rw [h1] at hld
      simp only [ofReal_neg, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]
      rw [hld, mul_neg]
    rw [hleft_refl, sub_neg_eq_add]
    have hcont_r : Continuous (fun y : ℝ => M k ((2 : ℂ) + (y : ℂ) * I) * logDeriv completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I)) :=
      ((differentiable_M hk hsupp).continuous.comp (by fun_prop)).mul hΛd
    have hcont_l : Continuous (fun y : ℝ => M k ((-1 : ℂ) - (y : ℂ) * I) * logDeriv completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I)) :=
      ((differentiable_M hk hsupp).continuous.comp (by fun_prop)).mul hΛd
    rw [← intervalIntegral.integral_add (hcont_r.intervalIntegrable _ _) (hcont_l.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun y _ => by ring
  have hvert_tend : Tendsto (fun n : ℕ =>
      I * ∫ y in (-T n)..(T n), (M k ((2 : ℂ) + (y : ℂ) * I) + M k ((-1 : ℂ) - (y : ℂ) * I)) *
        logDeriv completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (I * ∫ t : ℝ, (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv completedRiemannZeta ((2 : ℂ) + (t : ℂ) * I))) := by
    have hneg_bot : Tendsto (fun n : ℕ => -T n) atTop atBot := tendsto_neg_atTop_atBot.comp hT_top
    exact (intervalIntegral_tendsto_integral hΛ_int hneg_bot hT_top).const_mul I
  have hlhs_tend : Tendsto (fun n : ℕ =>
      rectInt (fun s => M k s * logDeriv completedRiemannZeta s) (-1) 2 (-T n) (T n))
      atTop (𝓝 (I * ∫ t : ℝ, (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv completedRiemannZeta ((2 : ℂ) + (t : ℂ) * I))) := by
    have hsum := hhoriz_tend.add hvert_tend
    rw [zero_add] at hsum
    refine hsum.congr fun n => ?_
    unfold rectInt
    simp only [ofReal_neg, ofReal_one, ofReal_ofNat]
    rw [hvert_eq n]
  have hrhs_tend : Tendsto (fun n : ℕ =>
      rectInt (fun s => M k s * logDeriv completedRiemannZeta s) (-1) 2 (-T n) (T n))
      atTop (𝓝 (2 * π * I * ((∑' ρ : ZetaZeros, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ)) - M k 0 - M k 1))) := by
    have h1 := ((hzero_tend.sub (tendsto_const_nhds (x := M k 0))).sub
      (tendsto_const_nhds (x := M k 1))).const_mul (2 * π * I)
    exact h1.congr fun n => (hSn_eq n).symm
  have heq := tendsto_nhds_unique hrhs_tend hlhs_tend
  have h2piI : (2 * π * I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr pi_ne_zero)) I_ne_zero
  have hdiv := congrArg (· / (2 * π * I)) heq
  rw [mul_div_cancel_left₀ _ h2piI] at hdiv
  have hsimp : (I * ∫ t : ℝ, (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
      logDeriv completedRiemannZeta ((2 : ℂ) + (t : ℂ) * I)) / (2 * π * I) =
      (1 / (2 * π : ℂ)) * ∫ t : ℝ, (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv completedRiemannZeta ((2 : ℂ) + (t : ℂ) * I) := by
    have h2pi : (2 * π : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr pi_ne_zero)
    field_simp [h2pi, I_ne_zero]
  rw [hsimp] at hdiv
  linear_combination hdiv

/- Section 5: Non-Archimedean Term -/

lemma differentiableAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have heq : Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) :=
    funext Gammaℝ_def
  rw [heq]
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ (-w / 2)) s :=
    (differentiableAt_const _).cpow (by fun_prop) (Or.inl (by simp [pi_pos]))
  have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (w / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) fun m h => by
      have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).comp s (by fun_prop)
  exact h1.mul h2

lemma inv_pow4_le_two_inv_one_add_sq (t : ℝ) : ((1 + |t|) ^ 4)⁻¹ ≤ 2 * (1 + t ^ 2)⁻¹ := by
  have h1 : (1 : ℝ) ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
  have hsq : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 4 := by
    nlinarith [sq_nonneg (1 + |t|), show (1 + |t|) ^ 4 = ((1 + |t|) ^ 2) ^ 2 by ring]
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_abs t, abs_nonneg t]

lemma logDeriv_completedZeta_eq_add {s : ℂ} (hs : 1 < s.re) :
    logDeriv completedRiemannZeta s = logDeriv Gammaℝ s + logDeriv riemannZeta s := by
  have hG_ne : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
  have hev : completedRiemannZeta =ᶠ[𝓝 s] fun w => Gammaℝ w * riemannZeta w := by
    filter_upwards [hopen.mem_nhds hs] with w hw
    have hw0 : w ≠ 0 := fun h => by rw [h, zero_re] at hw; linarith
    have hGw : Gammaℝ w ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
    rw [riemannZeta_def_of_ne_zero hw0, mul_div_cancel₀ _ hGw]
  have hld : logDeriv completedRiemannZeta s = logDeriv (fun w => Gammaℝ w * riemannZeta w) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hζ_diff : DifferentiableAt ℂ riemannZeta s :=
    differentiableAt_riemannZeta (fun h => by rw [h, one_re] at hs; linarith)
  rw [hld, logDeriv_mul s hG_ne hζ_ne (differentiableAt_Gammaℝ (by linarith)) hζ_diff]

lemma summable_vonMangoldt_div_sq :
    Summable (fun n : ℕ => Λ n / (n : ℝ) ^ 2) := by
  have h32 : Summable (fun n : ℕ => (2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_nat_rpow.mpr (by norm_num)).mul_left 2
  refine h32.of_nonneg_of_le (fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hlog_le : Real.log n ≤ 2 * √n := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
    have h2 : Real.log (√n) = Real.log n / 2 := Real.log_sqrt hn_pos.le
    linarith
  have hΛ : Λ n ≤ 2 * √n :=
    ArithmeticFunction.vonMangoldt_le_log.trans hlog_le
  have hrpow : (n : ℝ) ^ (-(3 / 2 : ℝ)) = √n / (n : ℝ) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← rpow_natCast (n : ℝ) 2, ← rpow_sub hn_pos]
    congr 1; norm_num
  rw [hrpow, mul_div_assoc']
  exact div_le_div_of_nonneg_right hΛ (sq_nonneg _)

lemma logDeriv_riemannZeta_eq_neg_tsum {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannZeta s = - ∑' n : ℕ, (Λ n : ℂ) / (n : ℂ) ^ s := by
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have heq : LSeries (fun n => (Λ n : ℂ)) s =
      ∑' n : ℕ, (Λ n : ℂ) / (n : ℂ) ^ s := by
    unfold LSeries
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · simp [hn, LSeries.term]
  rw [logDeriv_apply]
  rw [neg_div] at hL
  rw [← heq, hL, neg_neg]

lemma norm_logDeriv_riemannZeta_two_le (t : ℝ) :
    ‖logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖ ≤
      ∑' n : ℕ, Λ n / (n : ℝ) ^ 2 := by
  rw [logDeriv_riemannZeta_eq_neg_tsum (by simp), norm_neg]
  have hbd : ∀ n : ℕ, ‖(Λ n : ℂ) / (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)‖ =
      Λ n / (n : ℝ) ^ 2 := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp
  refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr hbd)
  exact summable_vonMangoldt_div_sq.congr fun n => (hbd n).symm

lemma integrable_M_logDeriv_zeta {k : ℝ → ℂ} (hk : Continuous k) (hsupp : HasCompactSupport k) (hdec4 : MDecay4 k) :
    Integrable (fun t : ℝ =>
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨C_M, hC_M, hdec⟩ := hdec4 (-1) 2
  set C_ζ := ∑' n : ℕ, Λ n / (n : ℝ) ^ 2
  have hC_ζ : 0 ≤ C_ζ := tsum_nonneg fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  have hcont : Continuous (fun t : ℝ =>
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) := by
    have hM1 : Continuous (fun t : ℝ => M k ((2 : ℂ) + (t : ℂ) * I)) :=
      (differentiable_M hk hsupp).continuous.comp (by fun_prop)
    have hM2 : Continuous (fun t : ℝ => M k ((-1 : ℂ) - (t : ℂ) * I)) :=
      (differentiable_M hk hsupp).continuous.comp (by fun_prop)
    have hζd : Continuous (fun t : ℝ => logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) := by
      have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
      have hζ_an : AnalyticOnNhd ℂ riemannZeta {z : ℂ | 1 < z.re} :=
        DifferentiableOn.analyticOnNhd (fun z hz =>
          (differentiableAt_riemannZeta (fun h => by subst h; simp at hz)).differentiableWithinAt) hopen
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hmem : (2 : ℂ) + (t : ℂ) * I ∈ {z : ℂ | 1 < z.re} := by simp
      have hne : riemannZeta ((2 : ℂ) + (t : ℂ) * I) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp)
      exact (((hζ_an.deriv _ hmem).continuousAt).div (hζ_an _ hmem).continuousAt hne).comp
        (f := fun y : ℝ => (2 : ℂ) + (y : ℂ) * I) (by fun_prop)
    exact (hM1.add hM2).mul hζd
  have hdom : Integrable (fun t : ℝ => (4 * C_M * C_ζ) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  have h1 : ‖M k ((2 : ℂ) + (t : ℂ) * I)‖ ≤ C_M / (1 + |t|) ^ 4 := by
    simpa using hdec ((2 : ℂ) + (t : ℂ) * I) (by simp; norm_num) (by simp)
  have h2 : ‖M k ((-1 : ℂ) - (t : ℂ) * I)‖ ≤ C_M / (1 + |t|) ^ 4 := by
    simpa [abs_neg] using hdec ((-1 : ℂ) - (t : ℂ) * I) (by simp) (by simp; norm_num)
  have h3 : ‖M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)‖ ≤ 2 * C_M / (1 + |t|) ^ 4 := by
    calc ‖M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)‖
        ≤ ‖M k ((2 : ℂ) + (t : ℂ) * I)‖ + ‖M k ((-1 : ℂ) - (t : ℂ) * I)‖ := norm_add_le _ _
      _ ≤ C_M / (1 + |t|) ^ 4 + C_M / (1 + |t|) ^ 4 := add_le_add h1 h2
      _ = 2 * C_M / (1 + |t|) ^ 4 := by ring
  have h4 := norm_logDeriv_riemannZeta_two_le t
  calc ‖M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)‖ *
        ‖logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖
      ≤ (2 * C_M / (1 + |t|) ^ 4) * C_ζ := mul_le_mul h3 h4 (norm_nonneg _) (by positivity)
    _ = 2 * C_M * C_ζ * ((1 + |t|) ^ 4)⁻¹ := by ring
    _ ≤ 2 * C_M * C_ζ * (2 * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (inv_pow4_le_two_inv_one_add_sq t) (by positivity)
    _ = 4 * C_M * C_ζ * (1 + t ^ 2)⁻¹ := by ring

lemma nonArchimedean_integral {k : ℝ → ℂ} (hk2 : ContDiff ℝ 2 k) (hsupp : HasCompactSupport k) (hdec4 : MDecay4 k) :
    (1 / (2 * π : ℂ)) * ∫ t : ℝ,
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I) =
      - ∑' n : ℕ, ((Λ n / √n : ℝ) : ℂ) *
        (k (Real.log n) + k (-Real.log n)) := by
  let k_refl : ℝ → ℂ := fun u => k (-u)
  have hk2_refl : ContDiff ℝ 2 k_refl := hk2.comp contDiff_neg
  have hsupp_refl : HasCompactSupport k_refl := hsupp.comp_homeomorph (Homeomorph.neg ℝ)
  obtain ⟨C_M, hC_M, hdec⟩ := hdec4 (-1) 2
  have hM_int : Integrable (fun t : ℝ => ‖M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)‖) := by
    have hcont : Continuous (fun t : ℝ => ‖M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)‖) :=
      (((differentiable_M hk2.continuous hsupp).continuous.comp (by fun_prop)).add
        ((differentiable_M hk2.continuous hsupp).continuous.comp (by fun_prop))).norm
    refine (integrable_inv_one_add_sq.const_mul (4 * C_M)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have h1 : ‖M k ((2 : ℂ) + (t : ℂ) * I)‖ ≤ C_M / (1 + |t|) ^ 4 := by
      simpa using hdec ((2 : ℂ) + (t : ℂ) * I) (by simp; norm_num) (by simp)
    have h2 : ‖M k ((-1 : ℂ) - (t : ℂ) * I)‖ ≤ C_M / (1 + |t|) ^ 4 := by
      simpa [abs_neg] using hdec ((-1 : ℂ) - (t : ℂ) * I) (by simp) (by simp; norm_num)
    calc ‖M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)‖
        ≤ 2 * C_M * ((1 + |t|) ^ 4)⁻¹ := by
          have := (norm_add_le _ _).trans (add_le_add h1 h2)
          linarith [show C_M / (1 + |t|) ^ 4 + C_M / (1 + |t|) ^ 4 = 2 * C_M * ((1 + |t|) ^ 4)⁻¹ by ring]
      _ ≤ 2 * C_M * (2 * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (inv_pow4_le_two_inv_one_add_sq t) (by positivity)
      _ = 4 * C_M * (1 + t ^ 2)⁻¹ := by ring
  let F : ℕ → ℝ → ℂ := fun n t =>
    (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
      ((Λ n : ℂ) / (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I))
  have hF_norm : ∀ n t, ‖F n t‖ =
      (Λ n / (n : ℝ) ^ 2) *
        ‖M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)‖ := fun n t => by
    dsimp only [F]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp [mul_comm]
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n => by
    have hcont : Continuous (F n) := by
      dsimp only [F]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [continuous_const]
      have hM1 : Continuous (fun t : ℝ => M k ((2 : ℂ) + (t : ℂ) * I)) :=
        (differentiable_M hk2.continuous hsupp).continuous.comp (by fun_prop)
      have hM2 : Continuous (fun t : ℝ => M k ((-1 : ℂ) - (t : ℂ) * I)) :=
        (differentiable_M hk2.continuous hsupp).continuous.comp (by fun_prop)
      have hcp : Continuous (fun t : ℝ => (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)) :=
        (continuous_const.cpow (by fun_prop) fun _ => Or.inl (by exact_mod_cast Nat.pos_of_ne_zero hn))
      refine (hM1.add hM2).mul (continuous_const.div hcp fun t => ?_)
      rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]; exact exp_ne_zero _
    refine (hM_int.const_mul (Λ n / (n : ℝ) ^ 2)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun t => (hF_norm n t).le)
  have hF_sum : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    have heq : (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) = fun n =>
        (Λ n / (n : ℝ) ^ 2) *
          ∫ t : ℝ, ‖M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)‖ := by
      ext n; simp_rw [hF_norm]; exact integral_const_mul _ _
    rw [heq]
    exact summable_vonMangoldt_div_sq.mul_right _
  have hsplit : (fun t : ℝ =>
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) =
      fun t => -(∑' n : ℕ, F n t) := by
    ext t
    rw [logDeriv_riemannZeta_eq_neg_tsum (by simp), mul_neg, ← tsum_mul_left]
  rw [hsplit, integral_neg, mul_neg, ← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [F]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  set L : ℝ := Real.log n
  have hL_eq : Complex.log (n : ℂ) = (L : ℂ) := by
    rw [← ofReal_natCast, ← ofReal_log hn_pos.le]
  have hcpow : ∀ t : ℝ, ((n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I))⁻¹ =
      ((√n : ℝ) : ℂ)⁻¹ * cexp (-((((2 : ℂ) + (t : ℂ) * I) - 1 / 2) * (L : ℂ))) := fun t => by
    rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← Complex.exp_neg, hL_eq,
      Real.sqrt_eq_rpow, rpow_def_of_pos hn_pos, ofReal_exp, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; simp only [ofReal_mul, ofReal_div, ofReal_one, ofReal_ofNat]; ring
  have hM_refl_eq : ∀ t : ℝ, M k ((-1 : ℂ) - (t : ℂ) * I) = M k_refl ((2 : ℂ) + (t : ℂ) * I) := fun t => by
    have := M_refl k ((2 : ℂ) + (t : ℂ) * I)
    simpa [k_refl, show (1 : ℂ) - ((2 : ℂ) + (t : ℂ) * I) = (-1 : ℂ) - (t : ℂ) * I by ring] using this
  have hnorm_e : ∀ t : ℝ, ‖cexp (-((((2 : ℂ) + (t : ℂ) * I) - 1 / 2) * (L : ℂ)))‖ =
      Real.exp (-(3 / 2 : ℝ) * L) := fun t => by
    rw [Complex.norm_exp]; congr 1
    simp only [neg_re, mul_re, sub_re, add_re, ofReal_re, ofReal_im, I_re, I_im, one_div, inv_re,
      re_ofNat, im_ofNat, normSq_ofNat, mul_zero, mul_one, sub_zero, add_zero, sub_im, add_im,
      mul_im, inv_im, neg_zero, zero_div]
    ring
  have hI1 : Integrable (fun t : ℝ => M k ((2 : ℂ) + (t : ℂ) * I) *
      cexp (-((((2 : ℂ) + (t : ℂ) * I) - 1 / 2) * (L : ℂ)))) := by
    have hcont : Continuous (fun t : ℝ => M k ((2 : ℂ) + (t : ℂ) * I) *
        cexp (-((((2 : ℂ) + (t : ℂ) * I) - 1 / 2) * (L : ℂ)))) :=
      ((differentiable_M hk2.continuous hsupp).continuous.comp (by fun_prop)).mul (by fun_prop)
    refine (integrable_inv_one_add_sq.const_mul (2 * C_M * Real.exp (-(3 / 2 : ℝ) * L))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [norm_mul, hnorm_e]
    have h1 : ‖M k ((2 : ℂ) + (t : ℂ) * I)‖ ≤ C_M / (1 + |t|) ^ 4 := by
      simpa using hdec ((2 : ℂ) + (t : ℂ) * I) (by simp; norm_num) (by simp)
    calc ‖M k ((2 : ℂ) + (t : ℂ) * I)‖ * Real.exp (-(3 / 2 : ℝ) * L)
        ≤ C_M * ((1 + |t|) ^ 4)⁻¹ * Real.exp (-(3 / 2 : ℝ) * L) := by
          gcongr; simpa [div_eq_mul_inv] using h1
      _ ≤ C_M * (2 * (1 + t ^ 2)⁻¹) * Real.exp (-(3 / 2 : ℝ) * L) := by
          gcongr; exact inv_pow4_le_two_inv_one_add_sq t
      _ = 2 * C_M * Real.exp (-(3 / 2 : ℝ) * L) * (1 + t ^ 2)⁻¹ := by ring
  have hI2 : Integrable (fun t : ℝ => M k_refl ((2 : ℂ) + (t : ℂ) * I) *
      cexp (-((((2 : ℂ) + (t : ℂ) * I) - 1 / 2) * (L : ℂ)))) := by
    have hcont : Continuous (fun t : ℝ => M k_refl ((2 : ℂ) + (t : ℂ) * I) *
        cexp (-((((2 : ℂ) + (t : ℂ) * I) - 1 / 2) * (L : ℂ)))) :=
      ((differentiable_M hk2_refl.continuous hsupp_refl).continuous.comp (by fun_prop)).mul (by fun_prop)
    refine (integrable_inv_one_add_sq.const_mul (2 * C_M * Real.exp (-(3 / 2 : ℝ) * L))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [norm_mul, hnorm_e, ← hM_refl_eq]
    have h2 : ‖M k ((-1 : ℂ) - (t : ℂ) * I)‖ ≤ C_M / (1 + |t|) ^ 4 := by
      simpa [abs_neg] using hdec ((-1 : ℂ) - (t : ℂ) * I) (by simp) (by simp; norm_num)
    calc ‖M k ((-1 : ℂ) - (t : ℂ) * I)‖ * Real.exp (-(3 / 2 : ℝ) * L)
        ≤ C_M * ((1 + |t|) ^ 4)⁻¹ * Real.exp (-(3 / 2 : ℝ) * L) := by
          gcongr; simpa [div_eq_mul_inv] using h2
      _ ≤ C_M * (2 * (1 + t ^ 2)⁻¹) * Real.exp (-(3 / 2 : ℝ) * L) := by
          gcongr; exact inv_pow4_le_two_inv_one_add_sq t
      _ = 2 * C_M * Real.exp (-(3 / 2 : ℝ) * L) * (1 + t ^ 2)⁻¹ := by ring
  have hFn_eq : (fun t : ℝ => F n t) = fun t : ℝ =>
      ((Λ n / √n : ℝ) : ℂ) *
        (M k ((2 : ℂ) + (t : ℂ) * I) * cexp (-((((2 : ℂ) + (t : ℂ) * I) - 1 / 2) * (L : ℂ))) +
         M k_refl ((2 : ℂ) + (t : ℂ) * I) * cexp (-((((2 : ℂ) + (t : ℂ) * I) - 1 / 2) * (L : ℂ)))) := by
    ext t
    dsimp only [F]
    rw [div_eq_mul_inv, hcpow t, hM_refl_eq t]
    push_cast; ring
  rw [hFn_eq, integral_const_mul, integral_add hI1 hI2]
  have hf1 := fourier_inv_M hk2 hsupp 2 L
  have hf2 := fourier_inv_M hk2_refl hsupp_refl 2 L
  simp only [ofReal_ofNat] at hf1 hf2
  dsimp only [k_refl] at hf2
  linear_combination ((Λ n / √n : ℝ) : ℂ) * (hf1 + hf2)


/- Section 6: Digamma Weierstrass and Archimedean Term -/

lemma digamma_weierstrass {w : ℂ} (hw : 0 < w.re) :
    digamma w = -(eulerMascheroniConstant : ℂ) + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let W : ℂ → ℂ := fun z => -(eulerMascheroniConstant : ℂ) + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n))
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hGne : ∀ z ∈ U, Complex.Gamma z ≠ 0 := fun z hz => Gamma_ne_zero fun m h => by
    have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGa : AnalyticOnNhd ℂ Complex.Gamma U := DifferentiableOn.analyticOnNhd (fun z hz =>
    (Complex.differentiableAt_Gamma z fun m h => by
      have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt) hUo
  have hWa : AnalyticOnNhd ℂ W U := DifferentiableOn.analyticOnNhd (fun z₀ hz₀ => by
    have hz₀' : 0 < z₀.re := hz₀
    let B : Set ℂ := ball z₀ (z₀.re / 2)
    have hBre : ∀ z ∈ B, z₀.re / 2 < z.re := fun z hz => by
      have h1 : |z.re - z₀.re| < z₀.re / 2 := (by simpa [sub_re] using abs_re_le_norm (z - z₀) : |z.re - z₀.re| ≤ ‖z - z₀‖).trans_lt (by simpa [B, mem_ball, dist_eq_norm] using hz)
      linarith [(abs_lt.mp h1).1]
    have hsum_inv : Summable (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (z₀.re / 2 + n)⁻¹) := by
      have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) :=
        ((summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective Nat.succ_injective).congr fun n => by simp [Nat.cast_add, Nat.cast_one]
      refine (h2.mul_left (max 1 (2 / z₀.re))).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (by positivity), rpow_natCast, sq, mul_inv,
        ← mul_assoc, mul_comm (max 1 (2 / z₀.re)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h1 : 1 ≤ max 1 (2 / z₀.re) * (z₀.re / 2) := by
        have := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (2 / z₀.re)) (by positivity : (0 : ℝ) ≤ z₀.re / 2)
        rwa [show 2 / z₀.re * (z₀.re / 2) = 1 by field_simp [hz₀'.ne']] at this
      have hlow : (n : ℝ) + 1 ≤ max 1 (2 / z₀.re) * (z₀.re / 2 + n) := by nlinarith [le_max_left (1 : ℝ) (2 / z₀.re), Nat.cast_nonneg (α := ℝ) n]
      have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hp.le)
      rw [inv_mul_cancel₀ hp.ne'] at this; rw [mul_assoc, mul_left_comm]; exact this
    have hdt : DifferentiableOn ℂ (fun z => ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n))) B :=
      differentiableOn_tsum_of_summable_norm (hu := hsum_inv.mul_left (‖z₀‖ + z₀.re / 2 + 1))
        (fun n => (differentiableOn_const _).sub ((differentiableOn_const _).div (by fun_prop) fun z hz h0 => by
          have := hBre z hz; have := congrArg re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]))
        isOpen_ball fun n z hz => by
          have hlt : ‖z - z₀‖ < z₀.re / 2 := by simpa [B, mem_ball, dist_eq_norm] using hz
          have hz_re := hBre z hz
          have hzn : z + (n : ℂ) ≠ 0 := fun h0 => by have := congrArg re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
          have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
          rw [show 1 / ((n : ℂ) + 1) - 1 / (z + n) = (z - 1) / (((n : ℂ) + 1) * (z + n)) by field_simp [hn1, hzn]; ring, norm_div, norm_mul,
            show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)],
            div_eq_mul_inv, mul_inv]
          have hnum : ‖z - 1‖ ≤ ‖z₀‖ + z₀.re / 2 + 1 := by have := norm_sub_norm_le z z₀; have := norm_sub_le z 1; simp at this; linarith
          have hd2 : z₀.re / 2 + n ≤ ‖z + (n : ℂ)‖ := by have := re_le_norm (z + (n : ℂ)); simp at this; linarith
          exact mul_le_mul hnum (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hd2) (by positivity)) (by positivity) (by positivity)
    exact ((differentiableAt_const _).add (hdt.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith))))).differentiableWithinAt) hUo
  have hreal : ∀ x : ℝ, 0 < x → x ≤ 1 → digamma (x : ℂ) = W (x : ℂ) := fun x hx0 hx1 => by
    let f : ℝ → ℝ := Real.log ∘ Real.Gamma
    have hfd : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ f y := fun y hy =>
      (Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]).log (Gamma_pos_of_pos hy).ne'
    have hfm : MonotoneOn (deriv f) (Ioi 0) := convexOn_log_Gamma.monotoneOn_deriv fun y hy => hfd y hy
    have hfr : ∀ y : ℝ, 0 < y → deriv f (y + 1) = deriv f y + 1 / y := fun y hy => by
      have hev : (fun t => f (t + 1)) =ᶠ[𝓝 y] fun t => f t + Real.log t := by
        filter_upwards [eventually_gt_nhds hy] with t ht
        simp only [f, Function.comp_apply, Gamma_add_one ht.ne', Real.log_mul ht.ne' (Gamma_pos_of_pos ht).ne', add_comm]
      rw [← deriv_comp_add_const, hev.deriv_eq, deriv_fun_add (hfd y hy) (differentiableAt_log hy.ne'), Real.deriv_log, one_div]
    have hft : ∀ (y : ℝ) (_ : 0 < y) (N : ℕ), deriv f (y + N) = deriv f y + ∑ n ∈ Finset.range N, 1 / (y + n) := fun y hy N => by
      induction N with
      | zero => simp
      | succ N ih => rw [Nat.cast_succ, show y + ((N : ℝ) + 1) = (y + N) + 1 by ring, hfr (y + N) (by positivity), ih, Finset.sum_range_succ]; ring
    have hf1 : deriv f 1 = -eulerMascheroniConstant := by
      have hG1 : DifferentiableAt ℝ Real.Gamma 1 := Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hd : deriv f 1 = deriv Real.Gamma 1 / Real.Gamma 1 := by
        simpa [f, div_eq_mul_inv, mul_comm] using ((Real.hasDerivAt_log (Gamma_pos_of_pos zero_lt_one).ne').comp 1 hG1.hasDerivAt).deriv
      rw [hd, Real.Gamma_one, div_one]; linarith [eulerMascheroniConstant_eq_neg_deriv]
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / (x + n) - 1 / ((n : ℝ) + 1)) =
        (-deriv f x - eulerMascheroniConstant) + (deriv f (x + N) - deriv f (1 + N)) := fun N => by
      rw [Finset.sum_sub_distrib, show ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1)) =
        ∑ n ∈ Finset.range N, (1 / (1 + (n : ℝ))) from Finset.sum_congr rfl fun _ _ => by ring_nf]
      linarith [hft x hx0 N, hft 1 zero_lt_one N]
    have herr : Tendsto (fun N : ℕ => deriv f (x + N) - deriv f (1 + N)) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := fun N : ℕ => (N : ℝ)⁻¹) (by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        have hle1 := hfm (show 0 < x + N by positivity) (show 0 < 1 + (N : ℝ) by positivity) (by linarith)
        have hle2 := hfm hNp (show 0 < x + N by positivity) (by linarith)
        have hgap : deriv f (1 + N) - deriv f N = (N : ℝ)⁻¹ := by rw [add_comm (1 : ℝ) N, hfr N hNp, one_div]; ring
        rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith)
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hhas : HasSum (fun n : ℕ => 1 / (x + n) - 1 / ((n : ℝ) + 1)) (-deriv f x - eulerMascheroniConstant) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun n => by linarith [one_div_le_one_div_of_le (show 0 < x + n by positivity) (by linarith : x + n ≤ (n : ℝ) + 1)]]
      have hlim := (tendsto_const_nhds (x := -deriv f x - eulerMascheroniConstant)).add herr
      rw [add_zero] at hlim; exact hlim.congr fun N => (hpart N).symm
    have htr : deriv f x = -eulerMascheroniConstant + ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (x + n)) := by
      have hn := hhas.neg.tsum_eq
      rw [show (fun n : ℕ => -(1 / (x + n) - 1 / ((n : ℝ) + 1))) = fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / (x + n) from funext fun _ => by ring] at hn
      linarith
    have hdr : digamma (x : ℂ) = ((deriv f x : ℝ) : ℂ) := by
      have hcG : DifferentiableAt ℂ Complex.Gamma (x : ℂ) := Complex.differentiableAt_Gamma (x : ℂ) fun m h => by
        have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hrG : DifferentiableAt ℝ Real.Gamma x := Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hde : deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := by
        have h1 := hcG.hasDerivAt.comp_ofReal; rw [show (fun t : ℝ => Complex.Gamma (t : ℂ)) = fun t : ℝ => (Real.Gamma t : ℂ) from funext Gamma_ofReal] at h1
        exact h1.unique hrG.hasDerivAt.ofReal_comp
      have hdf : deriv f x = deriv Real.Gamma x / Real.Gamma x := by
        simpa [f, div_eq_mul_inv, mul_comm] using ((Real.hasDerivAt_log (Gamma_pos_of_pos hx0).ne').comp x hrG.hasDerivAt).deriv
      rw [digamma_def, logDeriv_apply, hde, Gamma_ofReal, hdf, ofReal_div]
    rw [hdr, htr]; simp only [W, ofReal_add, ofReal_neg, ofReal_tsum]; congr 2; ext n; push_cast; ring
  exact ((hGa.deriv.div hGa hGne).eqOn_of_preconnected_of_frequently_eq hWa (convex_halfSpace_re_gt 0).isPreconnected (z₀ := (1 / 2 : ℂ)) (by simp [U]) (by
    rw [frequently_iff]; intro S hS; obtain ⟨V, hVo, hVm, hVs⟩ := mem_nhdsWithin.mp hS
    obtain ⟨ε, hε, hb⟩ := isOpen_iff.mp hVo (1 / 2 : ℂ) hVm
    let δ : ℝ := min (1 / 4) (ε / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
    refine ⟨((1 / 2 + δ : ℝ) : ℂ), hVs ⟨hb (by
      rw [mem_ball, dist_eq_norm, show ((1 / 2 + δ : ℝ) : ℂ) - (1 / 2 : ℂ) = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]; linarith [min_le_right (1 / 4 : ℝ) (ε / 2)]),
      fun h0 => by have := congrArg re h0; simp at this; linarith⟩,
      hreal (1 / 2 + δ) (by linarith) (by linarith [min_le_left (1 / 4 : ℝ) (ε / 2)])⟩)) hw


lemma norm_digamma_strip_le :
    ∃ C > 0, ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → ‖digamma w‖ ≤ C * (1 + |w.im|) := by
  have hsum : Summable (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1 / 4)⁻¹) := by
    have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
      have := (summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective Nat.succ_injective
      exact this.congr fun n => by simp [Nat.cast_add, Nat.cast_one]
    refine (h2.mul_left 4).of_nonneg_of_le (fun n => by positivity) fun n => ?_
    have h1 : ((n : ℝ) + 1) ^ (-2 : ℝ) = ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)⁻¹ := by
      rw [rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq, mul_inv]
    rw [h1, ← mul_assoc, mul_comm 4, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have hle : (n : ℝ) + 1 ≤ 4 * ((n : ℝ) + 1 / 4) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
    rw [inv_mul_cancel₀ hpos.ne'] at this
    linarith
  set S : ℝ := ∑' n : ℕ, ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1 / 4)⁻¹
  have hS_nn : 0 ≤ S := tsum_nonneg fun n => by positivity
  refine ⟨|eulerMascheroniConstant| + 3 * S + 1, by positivity, fun w hlo hhi => ?_⟩
  rw [digamma_weierstrass (by linarith)]
  have hterm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) - 1 / (w + n)‖ ≤
      (3 + |w.im|) * (((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1 / 4)⁻¹) := fun n => by
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hwn : w + (n : ℂ) ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [show 1 / ((n : ℂ) + 1) - 1 / (w + n) = (w - 1) / (((n : ℂ) + 1) * (w + n)) by field_simp [hn1, hwn]; ring,
      norm_div, norm_mul]
    have hnum : ‖w - 1‖ ≤ 3 + |w.im| := by
      have htri := norm_le_abs_re_add_abs_im (w - 1)
      have hre : |(w - 1).re| ≤ 3 := by simp [abs_le]; constructor <;> linarith
      have him : |(w - 1).im| = |w.im| := by simp
      linarith
    have hd1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hd2 : (n : ℝ) + 1 / 4 ≤ ‖w + (n : ℂ)‖ := by
      have := re_le_norm (w + (n : ℂ)); simp at this; linarith
    rw [hd1, div_eq_mul_inv, mul_inv]
    exact mul_le_mul hnum (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hd2) (by positivity))
      (by positivity) (by positivity)
  have hsum_bd : ‖∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n))‖ ≤ (3 + |w.im|) * S := by
    have hsn : Summable fun n : ℕ => ‖1 / ((n : ℂ) + 1) - 1 / (w + n)‖ :=
      (hsum.mul_left (3 + |w.im|)).of_nonneg_of_le (fun _ => norm_nonneg _) hterm
    refine (norm_tsum_le_tsum_norm hsn).trans ?_
    rw [← tsum_mul_left]
    exact hsn.tsum_le_tsum hterm (hsum.mul_left _)
  have h1 := norm_add_le (-(eulerMascheroniConstant : ℂ)) (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n)))
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at h1
  nlinarith [abs_nonneg w.im, abs_nonneg eulerMascheroniConstant]

lemma logDeriv_Gammaℝ_eq {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = (1 / 2 : ℂ) * (-(Real.log π : ℂ) + digamma (s / 2)) := by
  have heq : Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) :=
    funext Gammaℝ_def
  have h1_ne : (π : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_ne_zero)]; exact exp_ne_zero _
  have h2_ne : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero fun m h => by
    have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd1 : HasDerivAt (fun w : ℂ => (π : ℂ) ^ (-w / 2))
      ((π : ℂ) ^ (-s / 2) * (Real.log π : ℂ) * (-1 / 2)) s := by
    have hlin : HasDerivAt (fun w : ℂ => -w / 2) (-1 / 2) s := by
      simpa using (hasDerivAt_id s).neg.div_const 2
    have hcp := hlin.const_cpow (c := (π : ℂ)) (Or.inl (ofReal_ne_zero.mpr pi_ne_zero))
    rwa [← ofReal_log pi_pos.le] at hcp
  have hd2 : HasDerivAt (fun w : ℂ => Complex.Gamma (w / 2))
      (deriv Complex.Gamma (s / 2) * (1 / 2)) s := by
    have hG := (Complex.differentiableAt_Gamma (s / 2) fun m h => by
      have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const 2
    exact hG.comp s hlin
  rw [heq, logDeriv_mul s h1_ne h2_ne hd1.differentiableAt hd2.differentiableAt,
    logDeriv_apply, logDeriv_apply, hd1.deriv, hd2.deriv, digamma_def, logDeriv_apply]
  field_simp [h1_ne, h2_ne]

lemma norm_logDeriv_Gammaℝ_strip_le :
    ∃ C > 0, ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → ‖logDeriv Gammaℝ s‖ ≤ C * (1 + |s.im|) := by
  obtain ⟨C, hC, hbd⟩ := norm_digamma_strip_le
  refine ⟨C + |Real.log π| + 1, by positivity, fun s hlo hhi => ?_⟩
  rw [logDeriv_Gammaℝ_eq (by linarith), norm_mul]
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have hdig : ‖digamma (s / 2)‖ ≤ C * (1 + |s.im| / 2) := by
    have := hbd (s / 2) (by simp; linarith) (by simp; linarith)
    simpa [abs_div] using this
  have htri : ‖-(Real.log π : ℂ) + digamma (s / 2)‖ ≤ |Real.log π| + C * (1 + |s.im| / 2) := by
    calc ‖-(Real.log π : ℂ) + digamma (s / 2)‖
        ≤ ‖-(Real.log π : ℂ)‖ + ‖digamma (s / 2)‖ := norm_add_le _ _
      _ = |Real.log π| + ‖digamma (s / 2)‖ := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |Real.log π| + C * (1 + |s.im| / 2) := by linarith
  rw [h12]
  nlinarith [abs_nonneg s.im, abs_nonneg (Real.log π)]

lemma continuousOn_logDeriv_Gammaℝ : ContinuousOn (logDeriv Gammaℝ) {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hG_an : AnalyticOnNhd ℂ Gammaℝ {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_Gammaℝ hz).differentiableWithinAt) hopen
  have heq : logDeriv Gammaℝ = fun z => deriv Gammaℝ z / Gammaℝ z := rfl
  rw [heq]
  exact hG_an.deriv.continuousOn.div hG_an.continuousOn fun z hz => Gammaℝ_ne_zero_of_re_pos hz

lemma integrable_M_logDeriv_Gammaℝ {k : ℝ → ℂ} (hk : Continuous k) (hsupp : HasCompactSupport k) (hdec4 : MDecay4 k)
    {σ : ℝ} (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 2) :
    Integrable (fun t : ℝ => M k ((σ : ℂ) + (t : ℂ) * I) * logDeriv Gammaℝ ((σ : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨C_M, hC_M, hdec⟩ := hdec4 (1 / 2) 2
  obtain ⟨C_G, hC_G, hGbd⟩ := norm_logDeriv_Gammaℝ_strip_le
  have hcont : Continuous (fun t : ℝ => M k ((σ : ℂ) + (t : ℂ) * I) * logDeriv Gammaℝ ((σ : ℂ) + (t : ℂ) * I)) :=
    ((differentiable_M hk hsupp).continuous.comp (by fun_prop)).mul
      (continuousOn_logDeriv_Gammaℝ.comp_continuous (by fun_prop) fun t => by simp; linarith)
  refine (integrable_inv_one_add_sq.const_mul (2 * C_M * C_G)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  have h1 : ‖M k ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C_M / (1 + |t|) ^ 4 := by
    simpa using hdec ((σ : ℂ) + (t : ℂ) * I) (by simp; linarith) (by simp; linarith)
  have h2 : ‖logDeriv Gammaℝ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C_G * (1 + |t|) := by
    simpa using hGbd ((σ : ℂ) + (t : ℂ) * I) (by simp; linarith) (by simp; linarith)
  have hinv : ((1 + |t|) ^ 3)⁻¹ ≤ 2 * (1 + t ^ 2)⁻¹ := by
    have h1' : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hsq : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 3 := by nlinarith [sq_nonneg (1 + |t|)]
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_abs t, abs_nonneg t]
  have hdiv : (C_M / (1 + |t|) ^ 4) * (C_G * (1 + |t|)) = C_M * C_G * ((1 + |t|) ^ 3)⁻¹ := by
    have hne : (1 + |t|) ≠ 0 := by positivity
    field_simp [hne]
  calc ‖M k ((σ : ℂ) + (t : ℂ) * I)‖ * ‖logDeriv Gammaℝ ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ (C_M / (1 + |t|) ^ 4) * (C_G * (1 + |t|)) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = C_M * C_G * ((1 + |t|) ^ 3)⁻¹ := hdiv
    _ ≤ C_M * C_G * (2 * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 2 * C_M * C_G * (1 + t ^ 2)⁻¹ := by ring

lemma shift_Gammaℝ_integral {k : ℝ → ℂ} (hk : Continuous k) (hsupp : HasCompactSupport k) (hdec4 : MDecay4 k) :
    ∫ t : ℝ, M k ((2 : ℂ) + (t : ℂ) * I) * logDeriv Gammaℝ ((2 : ℂ) + (t : ℂ) * I) =
      ∫ t : ℝ, M k ((1 / 2 : ℂ) + (t : ℂ) * I) * logDeriv Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  obtain ⟨C_M, hC_M, hdec⟩ := hdec4 (1 / 2) 2
  obtain ⟨C_G, hC_G, hGbd⟩ := norm_logDeriv_Gammaℝ_strip_le
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hG_an : AnalyticOnNhd ℂ Gammaℝ {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_Gammaℝ hz).differentiableWithinAt) hopen
  have hdiff : DifferentiableOn ℂ (fun s => M k s * logDeriv Gammaℝ s) {z : ℂ | 0 < z.re} := fun z hz =>
    ((differentiable_M hk hsupp z).mul
      ((hG_an.deriv z hz).differentiableAt.div (hG_an z hz).differentiableAt
        (Gammaℝ_ne_zero_of_re_pos hz))).differentiableWithinAt
  have hrect0 : ∀ T : ℝ, 0 < T →
      rectInt (fun s => M k s * logDeriv Gammaℝ s) (1 / 2) 2 (-T) T = 0 := fun T _ =>
    rectInt_eq_zero_of_differentiableOn (hdiff.mono fun z ⟨hre, _⟩ => by
      rw [uIcc_of_le (by norm_num)] at hre; show 0 < z.re; linarith [hre.1])
  have hhoriz : Tendsto (fun n : ℕ =>
      (∫ x in (1 / 2 : ℝ)..2, M k ((x : ℂ) + ((-((n : ℝ) + 1) : ℝ) : ℂ) * I) *
          logDeriv Gammaℝ ((x : ℂ) + ((-((n : ℝ) + 1) : ℝ) : ℂ) * I)) -
      (∫ x in (1 / 2 : ℝ)..2, M k ((x : ℂ) + ((((n : ℝ) + 1) : ℝ) : ℂ) * I) *
          logDeriv Gammaℝ ((x : ℂ) + ((((n : ℝ) + 1) : ℝ) : ℂ) * I)))
      atTop (𝓝 0) := by
    have hbd_e : ∀ (n : ℕ) (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
        ‖∫ x in (1 / 2 : ℝ)..2, M k ((x : ℂ) + ((sgn * ((n : ℝ) + 1) : ℝ) : ℂ) * I) *
            logDeriv Gammaℝ ((x : ℂ) + ((sgn * ((n : ℝ) + 1) : ℝ) : ℂ) * I)‖ ≤
          2 * C_M * C_G / ((n : ℝ) + 1) ^ 3 := fun n sgn hsgn => by
      have habs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_M * C_G / ((n : ℝ) + 1) ^ 3) fun x hx => ?_).trans ?_
      · rw [uIoc_of_le (by norm_num)] at hx
        let z : ℂ := (x : ℂ) + ((sgn * ((n : ℝ) + 1) : ℝ) : ℂ) * I
        have hz_re : z.re = x := by simp [z]
        have hz_im : |z.im| = (n : ℝ) + 1 := by
          simp [z, abs_mul, habs, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have h1 : ‖M k z‖ ≤ C_M / (1 + ((n : ℝ) + 1)) ^ 4 := by
          have := hdec z (by rw [hz_re]; exact hx.1.le) (by rw [hz_re]; exact hx.2)
          rwa [hz_im] at this
        have h2 : ‖logDeriv Gammaℝ z‖ ≤ C_G * (1 + ((n : ℝ) + 1)) := by
          have := hGbd z (by rw [hz_re]; exact hx.1.le) (by rw [hz_re]; exact hx.2)
          rwa [hz_im] at this
        rw [norm_mul]
        calc ‖M k z‖ * ‖logDeriv Gammaℝ z‖
            ≤ (C_M / (1 + ((n : ℝ) + 1)) ^ 4) * (C_G * (1 + ((n : ℝ) + 1))) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = C_M * C_G / (1 + ((n : ℝ) + 1)) ^ 3 := by
              have hne : (1 + ((n : ℝ) + 1)) ≠ 0 := by positivity
              field_simp [hne]
          _ ≤ C_M * C_G / ((n : ℝ) + 1) ^ 3 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_left₀ (by positivity) (by linarith) 3)
      · rw [show |(2 : ℝ) - (1 / 2 : ℝ)| = 3 / 2 by norm_num]
        have hnn : 0 ≤ C_M * C_G / ((n : ℝ) + 1) ^ 3 := by positivity
        rw [show 2 * C_M * C_G / ((n : ℝ) + 1) ^ 3 = 2 * (C_M * C_G / ((n : ℝ) + 1) ^ 3) by ring]
        linarith
    have ht0 : Tendsto (fun n : ℕ => 4 * C_M * C_G / ((n : ℝ) + 1) ^ 3) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.div_atTop h1
    refine squeeze_zero_norm (fun n => ?_) ht0
    have hb1 := hbd_e n (-1) (Or.inr rfl)
    have hb2 := hbd_e n 1 (Or.inl rfl)
    simp only [neg_one_mul, one_mul] at hb1 hb2
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ 2 * C_M * C_G / ((n : ℝ) + 1) ^ 3 + 2 * C_M * C_G / ((n : ℝ) + 1) ^ 3 := add_le_add hb1 hb2
      _ = 4 * C_M * C_G / ((n : ℝ) + 1) ^ 3 := by ring
  have hT_top : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hT_bot : Tendsto (fun n : ℕ => -((n : ℝ) + 1)) atTop atBot := tendsto_neg_atTop_atBot.comp hT_top
  have hI2 := intervalIntegral_tendsto_integral
    (integrable_M_logDeriv_Gammaℝ hk hsupp hdec4 (σ := 2) (by norm_num) le_rfl) hT_bot hT_top
  have hI1 := intervalIntegral_tendsto_integral
    (integrable_M_logDeriv_Gammaℝ hk hsupp hdec4 (σ := 1 / 2) le_rfl (by norm_num)) hT_bot hT_top
  have hvert := (hI2.sub hI1).const_mul I
  have hsum := hhoriz.add hvert
  rw [zero_add] at hsum
  have hzero : Tendsto (fun n : ℕ => rectInt (fun s => M k s * logDeriv Gammaℝ s)
      (1 / 2) 2 (-((n : ℝ) + 1)) ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => (hrect0 ((n : ℝ) + 1) (by positivity)).symm
  have hsum' : Tendsto (fun n : ℕ => rectInt (fun s => M k s * logDeriv Gammaℝ s)
      (1 / 2) 2 (-((n : ℝ) + 1)) ((n : ℝ) + 1)) atTop
      (𝓝 (I * ((∫ t : ℝ, M k ((2 : ℂ) + (t : ℂ) * I) * logDeriv Gammaℝ ((2 : ℂ) + (t : ℂ) * I)) -
        (∫ t : ℝ, M k ((1 / 2 : ℂ) + (t : ℂ) * I) * logDeriv Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I))))) := by
    have hsum_cast := hsum
    simp only [ofReal_ofNat, ofReal_div, ofReal_one] at hsum_cast
    exact hsum_cast.congr fun n => by unfold rectInt; push_cast; rfl
  have heq := tendsto_nhds_unique hsum' hzero
  have hsub0 := (mul_eq_zero.mp heq).resolve_left I_ne_zero
  exact sub_eq_zero.mp hsub0


lemma hasDerivAt_conj_conj {g : ℂ → ℂ} {d z₀ : ℂ} (h : HasDerivAt g d (conj z₀)) :
    HasDerivAt (fun z => conj (g (conj z))) (conj d) z₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  have hcont : Tendsto (fun z : ℂ => conj z) (𝓝[≠] z₀) (𝓝[≠] (conj z₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz he => hz (by simpa using congrArg conj he)⟩
  refine (continuous_conj.continuousAt.tendsto.comp (h.comp hcont)).congr fun z => ?_
  simp [slope_def_field]

lemma Gammaℝ_conj (s : ℂ) :
    Gammaℝ (conj s) = conj (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul,
    show conj s / 2 = conj (s / 2) by simp [map_div₀, map_ofNat], Complex.Gamma_conj,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_ne_zero),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_ne_zero), ← exp_conj]
  congr 2
  rw [map_mul, ← ofReal_log pi_pos.le, conj_ofReal]
  simp [map_div₀, map_neg, map_ofNat]

lemma logDeriv_Gammaℝ_conj {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ (conj s) = conj (logDeriv Gammaℝ s) := by
  have hev : Gammaℝ =ᶠ[𝓝 s] fun z => conj (Gammaℝ (conj z)) :=
    Eventually.of_forall fun z => by dsimp only; rw [Gammaℝ_conj, conj_conj]
  have hd : HasDerivAt Gammaℝ (conj (deriv Gammaℝ (conj s))) s :=
    (hasDerivAt_conj_conj (differentiableAt_Gammaℝ (by simpa using hs)).hasDerivAt).congr_of_eventuallyEq hev
  have hder : deriv Gammaℝ (conj s) = conj (deriv Gammaℝ s) := by
    simpa using congrArg conj hd.deriv.symm
  rw [logDeriv_apply, logDeriv_apply, hder, Gammaℝ_conj, map_div₀]

def mu (τ : ℝ) : ℝ :=
  1 / (2 * π) * (digamma (1 / 4 + I * τ / 2)).re - Real.log π / (2 * π)

lemma arch_pointwise (k : ℝ → ℂ) (τ : ℝ) :
    (1 / (2 * π : ℂ)) * (M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * logDeriv Gammaℝ ((1 / 2 : ℂ) + (τ : ℂ) * I) +
      M (fun u => k (-u)) ((1 / 2 : ℂ) + ((-τ : ℝ) : ℂ) * I) * logDeriv Gammaℝ ((1 / 2 : ℂ) + ((-τ : ℝ) : ℂ) * I)) =
      M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (mu τ : ℂ) := by
  have hmr : M (fun u => k (-u)) ((1 / 2 : ℂ) + ((-τ : ℝ) : ℂ) * I) = M k ((1 / 2 : ℂ) + (τ : ℂ) * I) := by
    rw [← M_refl]; congr 1; push_cast; ring
  have hgc : logDeriv Gammaℝ ((1 / 2 : ℂ) + ((-τ : ℝ) : ℂ) * I) =
      conj (logDeriv Gammaℝ ((1 / 2 : ℂ) + (τ : ℂ) * I)) := by
    rw [show (1 / 2 : ℂ) + ((-τ : ℝ) : ℂ) * I = conj ((1 / 2 : ℂ) + (τ : ℂ) * I) by simp [map_ofNat]]
    exact logDeriv_Gammaℝ_conj (by simp)
  rw [hmr, hgc, ← mul_add, add_conj, logDeriv_Gammaℝ_eq (by simp)]
  have hre : ((1 / 2 : ℂ) * (-(Real.log π : ℂ) + digamma (((1 / 2 : ℂ) + (τ : ℂ) * I) / 2))).re =
      (1 / 2 : ℝ) * (-Real.log π + (digamma (1 / 4 + I * τ / 2)).re) := by
    rw [show ((1 / 2 : ℂ) + (τ : ℂ) * I) / 2 = 1 / 4 + I * τ / 2 by ring]
    simp [mul_re]
  rw [hre]; simp only [mu]; push_cast; ring

lemma integrable_M_mu {k : ℝ → ℂ} (hk : Continuous k) (hsupp : HasCompactSupport k)
    (hdec4 : MDecay4 k) :
    Integrable (fun τ : ℝ => M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (mu τ : ℂ)) := by
  have h1 := integrable_M_logDeriv_Gammaℝ hk hsupp hdec4 (σ := 1 / 2) le_rfl (by norm_num)
  have h2 := (integrable_M_logDeriv_Gammaℝ (hk.comp continuous_neg)
    (hsupp.comp_homeomorph (Homeomorph.neg ℝ)) (MDecay4_refl hdec4) (σ := 1 / 2) le_rfl (by norm_num)).comp_neg
  simp only [ofReal_div, ofReal_one, ofReal_ofNat] at h1 h2
  refine ((h1.add h2).const_mul (1 / (2 * π : ℂ))).congr (Eventually.of_forall fun τ => ?_)
  exact arch_pointwise k τ

lemma archimedean_nu_integral {k : ℝ → ℂ} (hk : Continuous k) (hsupp : HasCompactSupport k)
    (hdec4 : MDecay4 k) :
    (1 / (2 * π : ℂ)) * ∫ t : ℝ,
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv Gammaℝ ((2 : ℂ) + (t : ℂ) * I) =
      ∫ τ : ℝ, M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (mu τ : ℂ) := by
  let kr : ℝ → ℂ := fun u => k (-u)
  have hkr_c : Continuous kr := hk.comp continuous_neg
  have hkr_s : HasCompactSupport kr := hsupp.comp_homeomorph (Homeomorph.neg ℝ)
  have hkr_d : MDecay4 kr := MDecay4_refl hdec4
  have hi2 := integrable_M_logDeriv_Gammaℝ hk hsupp hdec4 (σ := 2) (by norm_num) le_rfl
  have hi2r := integrable_M_logDeriv_Gammaℝ hkr_c hkr_s hkr_d (σ := 2) (by norm_num) le_rfl
  have hi1 := integrable_M_logDeriv_Gammaℝ hk hsupp hdec4 (σ := 1 / 2) le_rfl (by norm_num)
  have hi1r := (integrable_M_logDeriv_Gammaℝ hkr_c hkr_s hkr_d (σ := 1 / 2) le_rfl (by norm_num)).comp_neg
  simp only [ofReal_div, ofReal_one, ofReal_ofNat] at hi2 hi2r hi1 hi1r
  have hsplit : ∫ t : ℝ, (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv Gammaℝ ((2 : ℂ) + (t : ℂ) * I) =
      (∫ t : ℝ, M k ((2 : ℂ) + (t : ℂ) * I) * logDeriv Gammaℝ ((2 : ℂ) + (t : ℂ) * I)) +
      (∫ t : ℝ, M kr ((2 : ℂ) + (t : ℂ) * I) * logDeriv Gammaℝ ((2 : ℂ) + (t : ℂ) * I)) := by
    rw [← integral_add hi2 hi2r]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have hmr : M k ((-1 : ℂ) - (t : ℂ) * I) = M kr ((2 : ℂ) + (t : ℂ) * I) := by
      have := M_refl k ((2 : ℂ) + (t : ℂ) * I)
      simpa [kr, show (1 : ℂ) - ((2 : ℂ) + (t : ℂ) * I) = (-1 : ℂ) - (t : ℂ) * I by ring] using this
    dsimp only; rw [hmr]; ring
  rw [hsplit, shift_Gammaℝ_integral hk hsupp hdec4, shift_Gammaℝ_integral hkr_c hkr_s hkr_d]
  have hneg : ∫ t : ℝ, M kr ((1 / 2 : ℂ) + (t : ℂ) * I) * logDeriv Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I) =
      ∫ t : ℝ, M kr ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I) * logDeriv Gammaℝ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I) :=
    (integral_neg_eq_self _ _).symm
  rw [hneg, ← integral_add hi1 hi1r, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun τ => arch_pointwise k τ)

/- Section 7: Convolution, Density `nuX`, and Target 1 (`R2.H2.R1.H1`) -/

def tildeC (g : ℝ → ℂ) : ℝ → ℂ := fun x => conj (g (-x))

def convC (f g : ℝ → ℂ) : ℝ → ℂ := f ⋆[ContinuousLinearMap.mul ℝ ℂ] tildeC g

lemma continuous_tildeC {g : ℝ → ℂ} (hg : Continuous g) : Continuous (tildeC g) :=
  continuous_conj.comp (hg.comp continuous_neg)

lemma hasCompactSupport_tildeC {g : ℝ → ℂ} (hgs : HasCompactSupport g) :
    HasCompactSupport (tildeC g) :=
  (hgs.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (g := conj) (map_zero _)

lemma hasCompactSupport_of_tsupport_Icc {k : ℝ → ℂ} {a b : ℝ} (h : tsupport k ⊆ Icc a b) :
    HasCompactSupport k :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport k) h

lemma contDiff_convC {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : Continuous g)
    (hfs : HasCompactSupport f) : ContDiff ℝ 2 (convC f g) := by
  have := hfs.contDiff_convolution_left (n := 2) (L := ContinuousLinearMap.mul ℝ ℂ)
    (μ := volume) hf (continuous_tildeC hg).locallyIntegrable
  simpa [convC] using this

lemma tsupport_convC_subset {f g : ℝ → ℂ} {L : ℝ}
    (hfs : tsupport f ⊆ Icc (-(L / 2)) (L / 2)) (hgs : tsupport g ⊆ Icc (-(L / 2)) (L / 2)) :
    tsupport (convC f g) ⊆ Icc (-L) L := by
  refine closure_minimal (fun x hx => ?_) isClosed_Icc
  by_contra hnot
  apply hx
  unfold convC
  rw [convolution_def]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Icc (-(L / 2)) (L / 2)
  · have hnt : t - x ∉ Icc (-(L / 2)) (L / 2) := fun h => hnot ⟨by linarith [ht.1, h.2], by linarith [ht.2, h.1]⟩
    have hg0 : g (t - x) = 0 := image_eq_zero_of_notMem_tsupport fun h => hnt (hgs h)
    simp [tildeC, neg_sub, hg0]
  · have hf0 : f t = 0 := image_eq_zero_of_notMem_tsupport fun h => ht (hfs h)
    simp [hf0]

lemma M_convC {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) (s : ℂ) :
    M (convC f g) s = M f s * conj (M g (1 - conj s)) := by
  have hgt := continuous_tildeC hg
  have hgst := hasCompactSupport_tildeC hgs
  let F : ℝ × ℝ → ℂ := fun p => f p.2 * tildeC g (p.1 - p.2) * cexp ((s - 1 / 2) * (p.1 : ℂ))
  have hFc : Continuous F := by
    change Continuous fun p : ℝ × ℝ => f p.2 * tildeC g (p.1 - p.2) * cexp ((s - 1 / 2) * (p.1 : ℂ))
    fun_prop
  have hFs : HasCompactSupport F := by
    refine HasCompactSupport.intro ((hgst.isCompact.add hfs.isCompact).prod hfs.isCompact) ?_
    rintro ⟨x, t⟩ hxt
    by_cases ht : t ∈ tsupport f
    · have hxt' : x - t ∉ tsupport (tildeC g) := fun h =>
        hxt ⟨by simpa using Set.add_mem_add h ht, ht⟩
      simp [F, image_eq_zero_of_notMem_tsupport hxt']
    · simp [F, image_eq_zero_of_notMem_tsupport ht]
  have hFint : Integrable F (volume.prod volume) := hFc.integrable_of_hasCompactSupport hFs
  have hstep1 : M (convC f g) s = ∫ x : ℝ, ∫ t : ℝ, F (x, t) := by
    unfold M convC
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [convolution_def, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [F, ContinuousLinearMap.mul_apply']
  rw [hstep1, integral_integral_swap hFint]
  have hinner : ∀ t : ℝ, ∫ x : ℝ, F (x, t) =
      f t * cexp ((s - 1 / 2) * (t : ℂ)) * conj (M g (1 - conj s)) := fun t => by
    have hshift : ∫ x : ℝ, F (x, t) =
        ∫ u : ℝ, f t * conj (g u) * cexp ((s - 1 / 2) * ((t - u : ℝ) : ℂ)) := by
      have hsub := integral_sub_left_eq_self
        (fun u : ℝ => f t * conj (g u) * cexp ((s - 1 / 2) * ((t - u : ℝ) : ℂ))) volume t
      rw [← hsub]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [F, tildeC, sub_sub_cancel, neg_sub]
    rw [hshift]
    have hfac : (fun u : ℝ => f t * conj (g u) * cexp ((s - 1 / 2) * ((t - u : ℝ) : ℂ))) =
        fun u => (f t * cexp ((s - 1 / 2) * (t : ℂ))) *
          conj (g u * cexp (((1 - conj s) - 1 / 2) * (u : ℂ))) := by
      ext u
      rw [map_mul, ← exp_conj]
      have harg : conj (((1 - conj s) - 1 / 2) * (u : ℂ)) = -(s - 1 / 2) * (u : ℂ) := by
        simp only [map_mul, map_sub, map_one, map_div₀, map_ofNat, conj_conj, conj_ofReal]
        ring
      rw [harg, show f t * cexp ((s - 1 / 2) * (t : ℂ)) * (conj (g u) * cexp (-(s - 1 / 2) * (u : ℂ))) =
        f t * conj (g u) * (cexp ((s - 1 / 2) * (t : ℂ)) * cexp (-(s - 1 / 2) * (u : ℂ))) by ring,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfac, integral_const_mul, integral_conj, M]
  simp_rw [hinner, integral_mul_const, M]

lemma MDecay4_convC {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    MDecay4 (convC f g) := fun a b => by
  obtain ⟨Cf, hCf, hbf⟩ := M_strip_decay hf hfs a b
  obtain ⟨Cg, hCg, hbg⟩ := M_strip_decay hg hgs (1 - b) (1 - a)
  refine ⟨Cf * Cg, mul_pos hCf hCg, fun s hsa hsb => ?_⟩
  rw [M_convC hf.continuous hg.continuous hfs hgs, norm_mul, RCLike.norm_conj]
  have h1 := hbf s hsa hsb
  have h2 : ‖M g (1 - conj s)‖ ≤ Cg / (1 + |s.im|) ^ 2 := by
    simpa using hbg (1 - conj s) (by simp; linarith) (by simp; linarith)
  calc ‖M f s‖ * ‖M g (1 - conj s)‖
      ≤ (Cf / (1 + |s.im|) ^ 2) * (Cg / (1 + |s.im|) ^ 2) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = Cf * Cg / (1 + |s.im|) ^ 4 := by rw [div_mul_div_comm]; congr 1; ring

lemma integrable_M_crit {k : ℝ → ℂ} (hk : Continuous k) (hsupp : HasCompactSupport k)
    (hdec4 : MDecay4 k) :
    Integrable (fun τ : ℝ => M k ((1 / 2 : ℂ) + (τ : ℂ) * I)) := by
  obtain ⟨C, hC, hbd⟩ := hdec4 (1 / 2) (1 / 2)
  have hcont : Continuous (fun τ : ℝ => M k ((1 / 2 : ℂ) + (τ : ℂ) * I)) :=
    (differentiable_M hk hsupp).continuous.comp (by fun_prop)
  refine (integrable_inv_one_add_sq.const_mul (2 * C)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun τ => ?_)
  have h1 : ‖M k ((1 / 2 : ℂ) + (τ : ℂ) * I)‖ ≤ C / (1 + |τ|) ^ 4 := by
    simpa using hbd ((1 / 2 : ℂ) + (τ : ℂ) * I) (by simp) (by simp)
  calc ‖M k ((1 / 2 : ℂ) + (τ : ℂ) * I)‖ ≤ C * ((1 + |τ|) ^ 4)⁻¹ := by simpa [div_eq_mul_inv] using h1
    _ ≤ C * (2 * (1 + τ ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (inv_pow4_le_two_inv_one_add_sq τ) hC.le
    _ = 2 * C * (1 + τ ^ 2)⁻¹ := by ring

lemma fourier_inv_crit {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hsupp : HasCompactSupport k) (u : ℝ) :
    k u = (1 / (2 * π : ℂ)) * ∫ τ : ℝ, M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * cexp (-I * (τ : ℂ) * (u : ℂ)) := by
  have h := (fourier_inv_M hk hsupp (1 / 2) u).symm
  simp only [ofReal_div, ofReal_one, ofReal_ofNat] at h
  rw [h]; congr 2; ext τ; congr 2; ring

def PiX (X τ : ℝ) : ℝ :=
  1 / (2 * π * (1 / 4 + τ ^ 2)) +
    1 / π * (((X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)).re

def PX (X τ : ℝ) : ℝ :=
  -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n / √n * Real.cos (τ * Real.log n)

def nuX (X τ : ℝ) : ℝ := mu τ + PiX X τ + PX X τ

lemma integrable_M_mul_cexp {k : ℝ → ℂ} (hk : Continuous k) (hsupp : HasCompactSupport k)
    (hdec4 : MDecay4 k) (y : ℝ) :
    Integrable (fun τ : ℝ => M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * cexp (-I * (τ : ℂ) * (y : ℂ))) := by
  refine (integrable_M_crit hk hsupp hdec4).norm.mono'
    (((differentiable_M hk hsupp).continuous.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun τ => ?_)
  rw [norm_mul, Complex.norm_exp]; simp

lemma integrable_M_mul_cos {k : ℝ → ℂ} (hk : Continuous k) (hsupp : HasCompactSupport k)
    (hdec4 : MDecay4 k) (y : ℝ) :
    Integrable (fun τ : ℝ => M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (Real.cos (τ * y) : ℂ)) := by
  refine (integrable_M_crit hk hsupp hdec4).norm.mono'
    (((differentiable_M hk hsupp).continuous.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun τ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

lemma prime_term_nu {k : ℝ → ℂ} {L : ℝ} (hk : ContDiff ℝ 2 k) (hks : tsupport k ⊆ Icc (-L) L)
    (hdec4 : MDecay4 k) :
    Integrable (fun τ : ℝ => M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (PX (Real.exp L) τ : ℂ)) ∧
    -(∑' n : ℕ, ((Λ n / √n : ℝ) : ℂ) * (k (Real.log n) + k (-Real.log n))) =
      ∫ τ : ℝ, M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (PX (Real.exp L) τ : ℂ) := by
  have hsupp := hasCompactSupport_of_tsupport_Icc hks
  set S := Finset.Ioc 0 ⌊Real.exp L⌋₊ with hS
  have heq_fn : (fun τ : ℝ => M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (PX (Real.exp L) τ : ℂ)) =
      fun τ : ℝ => ∑ n ∈ S, (-(1 / π : ℂ) * ((Λ n / √n : ℝ) : ℂ)) *
        (M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (Real.cos (τ * Real.log n) : ℂ)) := by
    ext τ; simp only [PX, ← hS]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hint : Integrable (fun τ : ℝ => M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (PX (Real.exp L) τ : ℂ)) := by
    rw [heq_fn]
    exact integrable_finsetSum _ fun n _ => (integrable_M_mul_cos hk.continuous hsupp hdec4 _).const_mul _
  refine ⟨hint, ?_⟩
  have hvan : ∀ n ∉ S, ((Λ n / √n : ℝ) : ℂ) * (k (Real.log n) + k (-Real.log n)) = 0 := fun n hn => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have hn' : ⌊Real.exp L⌋₊ < n := by simp only [S, Finset.mem_Ioc, not_and, not_le] at hn; exact hn hpos
      have hX : Real.exp L < n := (Nat.floor_lt (Real.exp_pos L).le).mp hn'
      have hlog : L < Real.log n := by rw [← Real.log_exp L]; exact Real.log_lt_log (Real.exp_pos L) hX
      have h1 : k (Real.log n) = 0 := image_eq_zero_of_notMem_tsupport fun h => by linarith [(hks h).2]
      have h2 : k (-Real.log n) = 0 := image_eq_zero_of_notMem_tsupport fun h => by linarith [(hks h).1]
      rw [h1, h2, add_zero, mul_zero]
  rw [tsum_eq_sum hvan, heq_fn,
    integral_finsetSum _ fun n _ => (integrable_M_mul_cos hk.continuous hsupp hdec4 _).const_mul _,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, fourier_inv_crit hk hsupp (Real.log n), fourier_inv_crit hk hsupp (-Real.log n),
    ← mul_add, ← integral_add (integrable_M_mul_cexp hk.continuous hsupp hdec4 _)
      (integrable_M_mul_cexp hk.continuous hsupp hdec4 _)]
  have hcos : ∀ τ : ℝ, M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * cexp (-I * τ * (Real.log n : ℂ)) +
      M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * cexp (-I * τ * ((-Real.log n : ℝ) : ℂ)) =
      2 * (M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (Real.cos (τ * Real.log n) : ℂ)) := fun τ => by
    rw [← mul_add, ofReal_cos, mul_left_comm, two_cos]
    rw [show -I * (τ : ℂ) * (Real.log n : ℂ) = -((τ * Real.log n : ℝ) : ℂ) * I by simp only [ofReal_mul]; ring,
      show -I * (τ : ℂ) * ((-Real.log n : ℝ) : ℂ) = ((τ * Real.log n : ℝ) : ℂ) * I by simp only [ofReal_mul, ofReal_neg]; ring]
    ring
  simp_rw [hcos]
  rw [integral_const_mul]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  have hhalf : (1 / (2 * π : ℂ)) * 2 = 1 / (π : ℂ) := by field_simp [hpi]
  linear_combination -(((Λ n / √n : ℝ) : ℂ) *
    (∫ τ : ℝ, M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (Real.cos (τ * Real.log n) : ℂ))) * hhalf

lemma pole_term_nu {k : ℝ → ℂ} {L : ℝ} (hL : 0 < L) (hk : ContDiff ℝ 2 k)
    (hks : tsupport k ⊆ Icc (-L) L) (hdec4 : MDecay4 k) :
    Integrable (fun τ : ℝ => M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (PiX (Real.exp L) τ : ℂ)) ∧
    M k 0 + M k 1 = ∫ τ : ℝ, M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (PiX (Real.exp L) τ : ℂ) := by
  have hsupp := hasCompactSupport_of_tsupport_Icc hks
  have hM_int := integrable_M_crit hk.continuous hsupp hdec4
  have hker : ∀ {E : ℝ → ℂ}, Integrable E →
      Integrable (Function.uncurry fun (u τ : ℝ) => M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * cexp (-I * τ * u) * E u)
        (volume.prod volume) := fun {E} hE => by
    refine (hE.mul_prod hM_int).norm.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((hM_int.aestronglyMeasurable.comp_snd.mul
        (by fun_prop : Continuous fun p : ℝ × ℝ => cexp (-I * p.2 * p.1)).aestronglyMeasurable).mul
        hE.aestronglyMeasurable.comp_fst)
    · simp only [Function.uncurry, norm_mul, Complex.norm_exp]; simp [mul_comm]
  have hweight : ∀ {E : ℝ → ℂ}, Integrable E →
      Integrable (fun τ : ℝ => M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * ∫ u : ℝ, E u * cexp (-I * τ * u)) ∧
      ∫ u : ℝ, k u * E u = (1 / (2 * π : ℂ)) * ∫ τ : ℝ, M k ((1 / 2 : ℂ) + (τ : ℂ) * I) *
        ∫ u : ℝ, E u * cexp (-I * τ * u) := fun {E} hE => by
    refine ⟨((hker hE).swap.integral_prod_left).congr (Eventually.of_forall fun τ => by
      simp only [Function.comp, Function.uncurry, Prod.swap]
      rw [← integral_const_mul]; congr 1; ext u; ring), ?_⟩
    have hsub : (fun u : ℝ => k u * E u) =
        fun u : ℝ => (1 / (2 * π : ℂ)) * ∫ τ : ℝ, M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * cexp (-I * τ * u) * E u := by
      ext u; rw [fourier_inv_crit hk hsupp u, mul_assoc, ← integral_mul_const]
    rw [hsub, integral_const_mul]; congr 1
    rw [integral_integral_swap (hker hE)]
    congr 1; ext τ; rw [← integral_const_mul]; congr 1; ext u; ring
  let E1 : ℝ → ℂ := fun u => (Real.exp (-|u| / 2) : ℂ)
  let E2 : ℝ → ℂ := (Icc (-L) L).indicator fun u => (Real.exp (|u| / 2) : ℂ)
  have hE1_int : Integrable E1 := by
    have h1 : IntegrableOn (fun u : ℝ => cexp ((1 / 2 : ℂ) * u)) (Iic 0) :=
      integrableOn_exp_mul_complex_Iic (by norm_num) 0
    have h2 : IntegrableOn (fun u : ℝ => cexp ((-(1 / 2) : ℂ) * u)) (Ioi 0) :=
      integrableOn_exp_mul_complex_Ioi (by norm_num) 0
    have e1 : EqOn E1 (fun u => cexp ((1 / 2 : ℂ) * u)) (Iic 0) := fun u hu => by
      simp only [E1, abs_of_nonpos (mem_Iic.mp hu), ofReal_exp]; congr 1; push_cast; ring
    have e2 : EqOn E1 (fun u => cexp ((-(1 / 2) : ℂ) * u)) (Ioi 0) := fun u hu => by
      simp only [E1, abs_of_pos (mem_Ioi.mp hu), ofReal_exp]; congr 1; push_cast; ring
    have hu := (h1.congr_fun e1.symm measurableSet_Iic).union (h2.congr_fun e2.symm measurableSet_Ioi)
    rwa [Iic_union_Ioi, integrableOn_univ] at hu
  have hE2_int : Integrable E2 :=
    ((by fun_prop : Continuous fun u : ℝ => (Real.exp (|u| / 2) : ℂ)).continuousOn.integrableOn_compact
      isCompact_Icc).integrable_indicator measurableSet_Icc
  have hFT1 : ∀ τ : ℝ, ∫ u : ℝ, E1 u * cexp (-I * τ * u) = 1 / ((1 / 4 : ℂ) + τ ^ 2) := fun τ => by
    have h1 : IntegrableOn (fun u : ℝ => cexp ((1 / 2 - I * τ) * u)) (Iic 0) :=
      integrableOn_exp_mul_complex_Iic (by simp) 0
    have h2 : IntegrableOn (fun u : ℝ => cexp ((-(1 / 2) - I * τ) * u)) (Ioi 0) :=
      integrableOn_exp_mul_complex_Ioi (by norm_num) 0
    have e1 : EqOn (fun u => E1 u * cexp (-I * τ * u)) (fun u => cexp ((1 / 2 - I * τ) * u)) (Iic 0) := fun u hu => by
      simp only [E1, abs_of_nonpos (mem_Iic.mp hu), ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : EqOn (fun u => E1 u * cexp (-I * τ * u)) (fun u => cexp ((-(1 / 2) - I * τ) * u)) (Ioi 0) := fun u hu => by
      simp only [E1, abs_of_pos (mem_Ioi.mp hu), ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) (h1.congr_fun e1.symm measurableSet_Iic)
      (h2.congr_fun e2.symm measurableSet_Ioi),
      setIntegral_congr_fun measurableSet_Iic e1, setIntegral_congr_fun measurableSet_Ioi e2,
      integral_exp_mul_complex_Iic (by simp) 0, integral_exp_mul_complex_Ioi (by norm_num) 0]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero]
    have ha : (1 / 2 : ℂ) - I * τ ≠ 0 := fun h => by have := congrArg re h; simp at this
    have hb : (-(1 / 2) : ℂ) - I * τ ≠ 0 := fun h => by have := congrArg re h; norm_num at this
    have hc : (1 / 4 : ℂ) + τ ^ 2 ≠ 0 := by
      rw [show (1 / 4 : ℂ) + τ ^ 2 = ((1 / 4 + τ ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact_mod_cast (by positivity : (1 / 4 + τ ^ 2 : ℝ) ≠ 0)
    rw [div_add_div _ _ ha hb, div_eq_div_iff (mul_ne_zero ha hb) hc]
    ring_nf; rw [I_sq]; ring
  have hFT2 : ∀ τ : ℝ, ∫ u : ℝ, E2 u * cexp (-I * τ * u) =
      ((2 * ((((Real.exp L : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)).re : ℝ) : ℂ) := fun τ => by
    set s : ℂ := 1 / 2 + I * τ with hs
    have hs0 : s ≠ 0 := fun h => by have := congrArg re h; simp [hs] at this
    have hsc : conj s = 1 / 2 - I * τ := by simp [hs, map_ofNat]; ring
    have hsc0 : conj s ≠ 0 := fun h => by have := congrArg re h; simp [hsc] at this
    have hind : (fun u : ℝ => E2 u * cexp (-I * τ * u)) =
        (Icc (-L) L).indicator (fun u => (Real.exp (|u| / 2) : ℂ) * cexp (-I * τ * u)) := by
      ext u; simp only [E2, indicator_mul_left]
    rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
    have hcont : Continuous fun u : ℝ => (Real.exp (|u| / 2) : ℂ) * cexp (-I * τ * u) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have e1 : EqOn (fun u => (Real.exp (|u| / 2) : ℂ) * cexp (-I * τ * u))
        (fun u => cexp (-s * u)) (uIcc (-L) 0) := fun u hu => by
      rw [uIcc_of_le (by linarith)] at hu
      simp only [abs_of_nonpos hu.2, ofReal_exp, ← Complex.exp_add, hs]; congr 1; push_cast; ring
    have e2 : EqOn (fun u => (Real.exp (|u| / 2) : ℂ) * cexp (-I * τ * u))
        (fun u => cexp (conj s * u)) (uIcc 0 L) := fun u hu => by
      rw [uIcc_of_le hL.le] at hu
      simp only [abs_of_nonneg hu.1, ofReal_exp, ← Complex.exp_add, hsc]; congr 1; push_cast; ring
    rw [intervalIntegral.integral_congr e1, intervalIntegral.integral_congr e2,
      integral_exp_mul_complex (neg_ne_zero.mpr hs0), integral_exp_mul_complex hsc0]
    have hexp : ∀ w : ℂ, ((Real.exp L : ℝ) : ℂ) ^ w = cexp (L * w) := fun w => by
      rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos L).ne'),
        ← ofReal_log (Real.exp_pos L).le, Real.log_exp]
    have hz : (cexp (-s * (0 : ℝ)) - cexp (-s * ((-L : ℝ) : ℂ))) / -s = (((Real.exp L : ℝ) : ℂ) ^ s - 1) / s := by
      rw [hexp]; simp only [ofReal_zero, mul_zero, Complex.exp_zero, ofReal_neg, mul_neg, neg_mul, neg_neg]
      rw [mul_comm s L, div_neg, ← neg_div, neg_sub]
    have hzc : (cexp (conj s * (L : ℝ)) - cexp (conj s * ((0 : ℝ) : ℂ))) / conj s =
        conj ((((Real.exp L : ℝ) : ℂ) ^ s - 1) / s) := by
      rw [hexp, map_div₀, map_sub, map_one, ← exp_conj, map_mul, conj_ofReal]
      simp only [ofReal_zero, mul_zero, Complex.exp_zero]; rw [mul_comm (conj s) L]
    rw [hz, hzc, add_conj]
  obtain ⟨hi1, he1⟩ := hweight hE1_int
  obtain ⟨hi2, he2⟩ := hweight hE2_int
  simp_rw [hFT1] at hi1 he1
  simp_rw [hFT2] at hi2 he2
  have hcomb : ∀ τ : ℝ, (1 / (2 * π : ℂ)) * (M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (1 / ((1 / 4 : ℂ) + τ ^ 2)) +
      M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * ((2 * ((((Real.exp L : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) /
        ((1 / 2 : ℂ) + I * τ)).re : ℝ) : ℂ)) =
      M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (PiX (Real.exp L) τ : ℂ) := fun τ => by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
    have hc : (1 / 4 : ℂ) + τ ^ 2 ≠ 0 := by
      rw [show (1 / 4 : ℂ) + τ ^ 2 = ((1 / 4 + τ ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact_mod_cast (by positivity : (1 / 4 + τ ^ 2 : ℝ) ≠ 0)
    simp only [PiX]; push_cast; field_simp
  have hint : Integrable (fun τ : ℝ => M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (PiX (Real.exp L) τ : ℂ)) :=
    ((hi1.add hi2).const_mul (1 / (2 * π : ℂ))).congr (Eventually.of_forall fun τ => hcomb τ)
  refine ⟨hint, ?_⟩
  have h01 : M k 0 + M k 1 = (∫ u : ℝ, k u * E1 u) + ∫ u : ℝ, k u * E2 u := by
    have hki1 : Integrable (fun u : ℝ => k u * E1 u) :=
      (hk.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hsupp.mul_right
    have hki2 : Integrable (fun u : ℝ => k u * (Real.exp (|u| / 2) : ℂ)) :=
      (hk.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hsupp.mul_right
    have hkE2 : (fun u : ℝ => k u * E2 u) = fun u => k u * (Real.exp (|u| / 2) : ℂ) := by
      ext u; by_cases hu : u ∈ Icc (-L) L
      · simp [E2, hu]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hu (hks h), zero_mul, zero_mul]
    rw [hkE2, ← integral_add hki1 hki2, M, M,
      ← integral_add (integrable_M_integrand hk.continuous hsupp 0) (integrable_M_integrand hk.continuous hsupp 1)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [E1]
    rw [← mul_add, ← mul_add]; congr 1
    rw [show ((0 : ℂ) - 1 / 2) * (u : ℂ) = ((-u / 2 : ℝ) : ℂ) by push_cast; ring,
      show ((1 : ℂ) - 1 / 2) * (u : ℂ) = ((u / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_exp, ← ofReal_exp, ← ofReal_add, ← ofReal_add]
    congr 1
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, neg_div]
    · rw [abs_of_nonpos hu, neg_neg, add_comm, neg_div]
  rw [h01, he1, he2, ← mul_add, ← integral_add hi1 hi2, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun τ => hcomb τ)

lemma explicit_formula_nu {k : ℝ → ℂ} {L : ℝ} (hL : 0 < L) (hk : ContDiff ℝ 2 k)
    (hks : tsupport k ⊆ Icc (-L) L) (hdec4 : MDecay4 k) :
    Summable (fun ρ : ZetaZeros => (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ)) ∧
    Integrable (fun τ : ℝ => M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (nuX (Real.exp L) τ : ℂ)) ∧
    (∑' ρ : ZetaZeros, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ)) =
      ∫ τ : ℝ, M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (nuX (Real.exp L) τ : ℂ) := by
  have hsupp := hasCompactSupport_of_tsupport_Icc hks
  have hsum := summable_zero_sum hdec4
  have hmu_int := integrable_M_mu hk.continuous hsupp hdec4
  obtain ⟨hpi_int, hpi_eq⟩ := pole_term_nu hL hk hks hdec4
  obtain ⟨hp_int, hp_eq⟩ := prime_term_nu hk hks hdec4
  have hnu_int : Integrable (fun τ : ℝ => M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (nuX (Real.exp L) τ : ℂ)) :=
    ((hmu_int.add hpi_int).add hp_int).congr (Eventually.of_forall fun τ => by simp [nuX]; ring)
  refine ⟨hsum, hnu_int, ?_⟩
  let kr : ℝ → ℂ := fun u => k (-u)
  have hkr_c : Continuous kr := hk.continuous.comp continuous_neg
  have hkr_s : HasCompactSupport kr := hsupp.comp_homeomorph (Homeomorph.neg ℝ)
  have hkr_d : MDecay4 kr := MDecay4_refl hdec4
  have hG_int : Integrable (fun t : ℝ =>
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv Gammaℝ ((2 : ℂ) + (t : ℂ) * I)) := by
    have hi1 := integrable_M_logDeriv_Gammaℝ hk.continuous hsupp hdec4 (σ := 2) (by norm_num) le_rfl
    have hi2 := integrable_M_logDeriv_Gammaℝ hkr_c hkr_s hkr_d (σ := 2) (by norm_num) le_rfl
    simp only [ofReal_ofNat] at hi1 hi2
    refine (hi1.add hi2).congr (Eventually.of_forall fun t => ?_)
    have hmr : M k ((-1 : ℂ) - (t : ℂ) * I) = M kr ((2 : ℂ) + (t : ℂ) * I) := by
      have := M_refl k ((2 : ℂ) + (t : ℂ) * I)
      simpa [kr, show (1 : ℂ) - ((2 : ℂ) + (t : ℂ) * I) = (-1 : ℂ) - (t : ℂ) * I by ring] using this
    dsimp only [Pi.add_apply]; rw [hmr]; ring
  have hζ_int := integrable_M_logDeriv_zeta hk.continuous hsupp hdec4
  have hΛ_int : Integrable (fun t : ℝ =>
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv completedRiemannZeta ((2 : ℂ) + (t : ℂ) * I)) :=
    (hG_int.add hζ_int).congr (Eventually.of_forall fun t => by
      dsimp only [Pi.add_apply]; rw [logDeriv_completedZeta_eq_add (by simp)]; ring)
  have hcontour := explicit_formula_contour hk.continuous hsupp hdec4 hΛ_int
  have hsplit : ∫ t : ℝ, (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv completedRiemannZeta ((2 : ℂ) + (t : ℂ) * I) =
      (∫ t : ℝ, (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv Gammaℝ ((2 : ℂ) + (t : ℂ) * I)) +
      (∫ t : ℝ, (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) := by
    rw [← integral_add hG_int hζ_int]
    exact integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [logDeriv_completedZeta_eq_add (by simp)]; ring)
  rw [hcontour, hsplit, mul_add, archimedean_nu_integral hk.continuous hsupp hdec4,
    nonArchimedean_integral hk hsupp hdec4, add_assoc, ← add_assoc (M k 0) (M k 1), hpi_eq, hp_eq]
  have hmp_int : Integrable (fun τ : ℝ => M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (mu τ : ℂ) +
      M k ((1 / 2 : ℂ) + (τ : ℂ) * I) * (PX (Real.exp L) τ : ℂ)) := hmu_int.add hp_int
  rw [← integral_add hmu_int hp_int, ← integral_add hpi_int hmp_int]
  exact integral_congr_ae (Eventually.of_forall fun τ => by simp [nuX]; ring)

def FT (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ u : ℝ, f u * cexp (I * z * u)

lemma FT_eq_M (f : ℝ → ℂ) (s : ℂ) : FT f ((s - 1 / 2) / I) = M f s := by
  unfold FT M
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only; rw [show I * ((s - 1 / 2) / I) * (u : ℂ) = (s - 1 / 2) * (u : ℂ) by field_simp [I_ne_zero]]

lemma FT_ofReal_eq_M (f : ℝ → ℂ) (τ : ℝ) : FT f (τ : ℂ) = M f ((1 / 2 : ℂ) + (τ : ℂ) * I) := by
  unfold FT M
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only; rw [show I * (τ : ℂ) * (u : ℂ) = ((1 / 2 : ℂ) + (τ : ℂ) * I - 1 / 2) * (u : ℂ) by ring]

theorem r2_h2_r1_h1 :
    let ν : ℝ → ℝ → ℝ := fun X τ => 1 / (2 * π) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re - Real.log π / (2 * π) + (1 / (2 * π * (1 / 4 + τ ^ 2)) + 1 / π * (((X : ℂ) ^ (1 / 2 + Complex.I * τ) - 1) / (1 / 2 + Complex.I * τ)).re) + -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n / √n * Real.cos (τ * Real.log n)
    let FT0 : (ℝ → ℂ) → ℂ → ℂ := fun f z => ∫ u : ℝ, f u * Complex.exp (Complex.I * z * u)
    ∀ L : ℝ, 0 < L → ∀ f g : ℝ → ℂ, ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2) → tsupport g ⊆ Set.Icc (-(L / 2)) (L / 2) →
      Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} => (analyticOrderNatAt riemannZeta ρ : ℂ) * FT0 f ((ρ - 1 / 2) / Complex.I) * (starRingEnd ℂ) (FT0 g ((starRingEnd ℂ) ((ρ - 1 / 2) / Complex.I)))) ∧
      MeasureTheory.Integrable (fun τ : ℝ => FT0 f τ * (starRingEnd ℂ) (FT0 g τ) * (ν (Real.exp L) τ : ℂ)) ∧
      ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, (analyticOrderNatAt riemannZeta ρ : ℂ) * FT0 f ((ρ - 1 / 2) / Complex.I) * (starRingEnd ℂ) (FT0 g ((starRingEnd ℂ) ((ρ - 1 / 2) / Complex.I))) = ∫ τ : ℝ, FT0 f τ * (starRingEnd ℂ) (FT0 g τ) * (ν (Real.exp L) τ : ℂ) := by
  intro ν FT0 L hL f g hf hg hfs hgs
  have hfc := hasCompactSupport_of_tsupport_Icc hfs
  have hgc := hasCompactSupport_of_tsupport_Icc hgs
  obtain ⟨hsum, hint, heq⟩ := explicit_formula_nu hL (contDiff_convC hf hg.continuous hfc)
    (tsupport_convC_subset hfs hgs) (MDecay4_convC hf hg hfc hgc)
  have hterm : ∀ s : ℂ, M (convC f g) s =
      FT0 f ((s - 1 / 2) / Complex.I) * (starRingEnd ℂ) (FT0 g ((starRingEnd ℂ) ((s - 1 / 2) / Complex.I))) := fun s => by
    rw [M_convC hf.continuous hg.continuous hfc hgc]
    have h1 : M f s = FT0 f ((s - 1 / 2) / Complex.I) := (FT_eq_M f s).symm
    have h2 : M g (1 - conj s) = FT0 g ((starRingEnd ℂ) ((s - 1 / 2) / Complex.I)) := by
      have harg : (starRingEnd ℂ) ((s - 1 / 2) / Complex.I) = ((1 - conj s) - 1 / 2) / Complex.I := by
        simp only [map_div₀, map_sub, map_one, map_ofNat, Complex.conj_I]
        field_simp [Complex.I_ne_zero]; ring
      rw [harg]; exact (FT_eq_M g (1 - conj s)).symm
    rw [h1, h2]
  have hcrit : ∀ τ : ℝ, M (convC f g) ((1 / 2 : ℂ) + (τ : ℂ) * I) =
      FT0 f τ * (starRingEnd ℂ) (FT0 g τ) := fun τ => by
    rw [M_convC hf.continuous hg.continuous hfc hgc]
    have h1 : M f ((1 / 2 : ℂ) + (τ : ℂ) * I) = FT0 f τ := (FT_ofReal_eq_M f τ).symm
    have h2 : M g (1 - conj ((1 / 2 : ℂ) + (τ : ℂ) * I)) = FT0 g τ := by
      rw [show (1 : ℂ) - conj ((1 / 2 : ℂ) + (τ : ℂ) * I) = (1 / 2 : ℂ) + (τ : ℂ) * I by simp [map_ofNat]; ring]
      exact (FT_ofReal_eq_M g τ).symm
    rw [h1, h2]
  have hnu_eq : ∀ τ : ℝ, nuX (Real.exp L) τ = ν (Real.exp L) τ := fun τ => by
    simp only [nuX, mu, PiX, PX, ν]
  have hfn2 : (fun τ : ℝ => M (convC f g) ((1 / 2 : ℂ) + (τ : ℂ) * I) * (nuX (Real.exp L) τ : ℂ)) =
      fun τ : ℝ => FT0 f τ * (starRingEnd ℂ) (FT0 g τ) * (ν (Real.exp L) τ : ℂ) := by
    ext τ; rw [hcrit τ, hnu_eq τ]
  rw [hfn2] at hint heq
  refine ⟨hsum.congr fun ρ => by rw [hterm (ρ : ℂ), mul_assoc], hint, ?_⟩
  rw [← heq]
  exact tsum_congr fun ρ => by rw [hterm (ρ : ℂ), mul_assoc]

/- Section 8: Target 2 (`R1.H1.R1.H3.R1.H1` Montgomery–Taylor Window Gram Identity) -/

def phiW (l L t : ℝ) : ℝ :=
  √(Real.cos (√2 * l * (t / L))) * smoothTransition (L / 2 - |t|)

def fkW (l L τ t : ℝ) : ℂ := (phiW l L t : ℂ) * cexp (-(I * τ * t))

lemma phiW_even (l L t : ℝ) : phiW l L (-t) = phiW l L t := by
  simp only [phiW, neg_div, mul_neg, Real.cos_neg, abs_neg]

lemma phiW_zero {l L t : ℝ} (ht : L / 2 ≤ |t|) : phiW l L t = 0 := by
  simp only [phiW, smoothTransition.zero_of_nonpos (by linarith : L / 2 - |t| ≤ 0), mul_zero]

lemma fkW_tsupport (l L τ : ℝ) : tsupport (fkW l L τ) ⊆ Icc (-(L / 2)) (L / 2) := by
  refine closure_minimal (fun t ht => ?_) isClosed_Icc
  by_contra hnot
  apply ht
  have habs : L / 2 < |t| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h | h
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs t)
    · exact lt_of_lt_of_le h (le_abs_self t)
  simp [fkW, phiW_zero habs.le]

lemma phiW_contDiff {l L : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hL : 2 < L) :
    ContDiff ℝ 2 (phiW l L) := by
  set a := √2 * l / L with ha_def
  have hs2 : 0 < √2 := sqrt_pos.mpr (by norm_num)
  have hs2' : √2 < 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hL0 : 0 < L := by linarith
  have ha : 0 < a := by positivity
  have haL : a * (L / 2) < π / 2 := by
    have h1 : a * (L / 2) = √2 * l / 2 := by rw [ha_def]; field_simp
    rw [h1]; have : √2 * l < 2 := by nlinarith
    linarith [pi_gt_three]
  have hc : L / 2 < π / 2 / a := by rw [lt_div_iff₀ ha]; linarith
  rw [contDiff_iff_contDiffAt]; intro t
  by_cases ht : |t| < π / 2 / a
  · have hcos : 0 < Real.cos (√2 * l * (t / L)) := by
      rw [show √2 * l * (t / L) = a * t by rw [ha_def]; ring]
      apply cos_pos_of_mem_Ioo
      have h1 : a * |t| < π / 2 := by rw [lt_div_iff₀ ha] at ht; linarith
      constructor <;> nlinarith [neg_abs_le t, le_abs_self t]
    have h1 : ContDiffAt ℝ 2 (fun t => √(Real.cos (√2 * l * (t / L)))) t :=
      ((contDiff_cos.comp (by fun_prop : ContDiff ℝ 2 fun t : ℝ => √2 * l * (t / L))).contDiffAt).sqrt hcos.ne'
    have h2 : ContDiffAt ℝ 2 (fun t => smoothTransition (L / 2 - |t|)) t := by
      by_cases h0 : t = 0
      · subst h0
        have hev : (fun t : ℝ => smoothTransition (L / 2 - |t|)) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_ball.mem_nhds (by simp; linarith : (0 : ℝ) ∈ ball 0 (L / 2 - 1))] with s hs
          rw [mem_ball, Real.dist_eq, sub_zero] at hs
          exact smoothTransition.one_of_one_le (by linarith)
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · exact smoothTransition.contDiff.contDiffAt.comp t (contDiffAt_const.sub (contDiffAt_abs h0))
    exact h1.mul h2
  · have hgt : L / 2 < |t| := lt_of_lt_of_le hc (not_lt.mp ht)
    have hev : phiW l L =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
      exact phiW_zero hs.le
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma fkW_contDiff {l L : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hL : 2 < L) (τ : ℝ) :
    ContDiff ℝ 2 (fkW l L τ) :=
  (ofRealCLM.contDiff.comp (phiW_contDiff hl0 hl1 hL)).mul
    (contDiff_exp.comp (contDiff_const.mul ofRealCLM.contDiff).neg)

lemma conj_FT_fkW (l L τ : ℝ) (w : ℂ) :
    conj (FT (fkW l L τ) (conj w)) = FT (fkW l L τ) w := by
  unfold FT
  rw [← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [fkW, phiW_even, map_mul, ← exp_conj, map_neg, conj_I,
    conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply, ofReal_neg]
  rw [show -(-I * (τ : ℂ) * -(t : ℂ)) = -(I * τ * t) by ring,
    show -I * w * -(t : ℂ) = I * w * t by ring]

lemma FT_fkW_im (l L τ s : ℝ) : (FT (fkW l L τ) (s : ℂ)).im = 0 := by
  have h := conj_FT_fkW l L τ (s : ℂ)
  rw [conj_ofReal] at h
  exact conj_eq_iff_im.mp h

theorem r1_h1_r1_h3_r1_h1 :
    ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ T : ℝ in atTop,
      let m := analyticOrderNatAt riemannZeta
      let L := l * Real.log (T / (2 * Real.pi))
      let d := ⌊L * T / (2 * Real.pi)⌋₊
      let φ := fun t : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * l * (t / L))) *
        Real.smoothTransition (L / 2 - |t|)
      let u := fun (z : ℂ) (k : Fin d) =>
        (∫ t : ℝ, (φ t : ℂ) * Complex.exp ((z - 1 / 2 - Complex.I * (T + (k : ℝ) * (2 * Real.pi / L))) * t)) /
          (Real.sqrt (L * ∫ t : ℝ, φ t ^ 2) : ℂ)
      let X := Real.exp L
      let ν := fun τ : ℝ =>
        (1 / (2 * Real.pi)) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re - Real.log Real.pi / (2 * Real.pi) +
        (1 / (2 * Real.pi * (1 / 4 + τ ^ 2)) +
          (1 / Real.pi) * (((X : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * τ) - 1) / ((1 / 2 : ℂ) + Complex.I * τ)).re) -
        (1 / Real.pi) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
          ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.cos (τ * Real.log n)
      ∀ j k : Fin d,
        (∑' z : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}, (m z.1 : ℂ) * u z.1 j * u z.1 k).re =
          ∫ τ : ℝ, (u (1 / 2 + Complex.I * τ) j).re * (u (1 / 2 + Complex.I * τ) k).re * ν τ := by
  intro l hl
  have hLev : ∀ᶠ T : ℝ in atTop, 2 < l * Real.log (T / (2 * π)) :=
    ((Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 2 * π))).const_mul_atTop
      hl.1).eventually_gt_atTop 2
  filter_upwards [hLev] with T hT
  intro m L d φ u X ν j k
  set τj : ℝ := T + (j : ℝ) * (2 * π / L)
  set τk : ℝ := T + (k : ℝ) * (2 * π / L)
  set c : ℝ := Real.sqrt (L * ∫ t : ℝ, φ t ^ 2)
  have hu : ∀ (z : ℂ) (i : Fin d),
      u z i = FT (fkW l L (T + (i : ℝ) * (2 * π / L))) ((z - 1 / 2) / I) / (c : ℂ) := fun z i => by
    simp only [u, FT, fkW, phiW, φ, c]
    congr 2; ext t
    rw [mul_assoc _ (cexp _) (cexp _), ← Complex.exp_add]
    congr 2; rw [mul_div_cancel₀ _ Complex.I_ne_zero]; push_cast; ring
  have hline : ∀ τ : ℝ, ((1 / 2 + I * τ) - 1 / 2) / I = (τ : ℂ) := fun τ => by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ Complex.I_ne_zero]
  obtain ⟨_, hint, hW⟩ := r2_h2_r1_h1 L (by linarith) (fkW l L τj) (fkW l L τk)
    (fkW_contDiff hl.1 hl.2 hT τj) (fkW_contDiff hl.1 hl.2 hT τk)
    (fkW_tsupport l L τj) (fkW_tsupport l L τk)
  have hnu_eq : ∀ τ : ℝ, nuX X τ =
      1 / (2 * π) * (Complex.digamma (1 / 4 + I * τ / 2)).re - Real.log π / (2 * π) +
      (1 / (2 * π * (1 / 4 + τ ^ 2)) + 1 / π * (((X : ℂ) ^ (1 / 2 + I * τ) - 1) / (1 / 2 + I * τ)).re) +
      -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n / √n * Real.cos (τ * Real.log n) := fun τ => by
    simp only [nuX, mu, PiX, PX]
  have hW' : (∑' z : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1},
      (analyticOrderNatAt riemannZeta z : ℂ) * FT (fkW l L τj) ((z - 1 / 2) / I) *
        (starRingEnd ℂ) (FT (fkW l L τk) ((starRingEnd ℂ) ((z - 1 / 2) / I)))) =
      ∫ τ : ℝ, FT (fkW l L τj) τ * (starRingEnd ℂ) (FT (fkW l L τk) τ) * (nuX X τ : ℂ) := by
    simpa only [FT, hnu_eq] using hW
  have hint' : Integrable (fun τ : ℝ => FT (fkW l L τj) τ * (starRingEnd ℂ) (FT (fkW l L τk) τ) * (nuX X τ : ℂ)) := by
    simpa only [FT, hnu_eq] using hint
  have hL1 : (∑' z : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}, (m z.1 : ℂ) * u z.1 j * u z.1 k) =
      (∑' z : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1},
        (analyticOrderNatAt riemannZeta z : ℂ) * FT (fkW l L τj) ((z - 1 / 2) / I) *
          (starRingEnd ℂ) (FT (fkW l L τk) ((starRingEnd ℂ) ((z - 1 / 2) / I)))) / ((c ^ 2 : ℝ) : ℂ) := by
    rw [← tsum_div_const]
    refine tsum_congr fun z => ?_
    rw [hu z.1 j, hu z.1 k, conj_FT_fkW]
    push_cast; simp only [m]; ring
  rw [hL1, hW', Complex.div_ofReal_re]
  have hpt : ∀ τ : ℝ, (u (1 / 2 + I * τ) j).re * (u (1 / 2 + I * τ) k).re * ν τ =
      ((FT (fkW l L τj) τ * (starRingEnd ℂ) (FT (fkW l L τk) τ) * (nuX X τ : ℂ)).re) / c ^ 2 := fun τ => by
    rw [hu _ j, hu _ k, hline]
    have hj := FT_fkW_im l L τj τ
    have hk := FT_fkW_im l L τk τ
    have hν : ν τ = nuX X τ := by simp only [ν, nuX, mu, PiX, PX]; ring
    rw [hν]
    simp only [Complex.div_ofReal_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, hj, hk,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hpt, integral_div]
  congr 1
  exact (integral_re hint').symm

end
end OMA_RZExplicit

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H3_R1.H1 :=
  OMA_RZExplicit.r1_h1_r1_h3_r1_h1
