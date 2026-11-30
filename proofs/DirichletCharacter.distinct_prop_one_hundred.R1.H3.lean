import OMAReductions.R_DirichletCharacter_distinct_prop_one_hundred_R1
import Mathlib

/-! Ultra-compact Riemann-von Mangoldt formula for primitive Dirichlet L-functions. -/

namespace OMA_DirichletRvM

open Real MeasureTheory Complex Filter Topology Set ZetaZeros Metric
open scoped BigOperators ComplexConjugate

/- Section 1: Primitive Dirichlet Characters, Completed L-Functions, and Symmetries -/

noncomputable def aχ {M : ℕ} (χ : DirichletCharacter ℂ M) : ℝ :=
  by classical exact if χ.Even then 0 else 1

lemma aχ_bounds {M : ℕ} (χ : DirichletCharacter ℂ M) : 0 ≤ aχ χ ∧ aχ χ ≤ 1 := by
  classical dsimp [aχ]; split_ifs <;> norm_num

lemma gammaFactor_eq {M : ℕ} (χ : DirichletCharacter ℂ M) (s : ℂ) :
    DirichletCharacter.gammaFactor χ s = Gammaℝ (s + (aχ χ : ℂ)) := by
  classical dsimp [DirichletCharacter.gammaFactor, aχ]; split_ifs <;> simp

lemma gammaFactor_ne_zero {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rw [gammaFactor_eq]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith [(aχ_bounds χ).1])

lemma gammaFactor_analyticOn {M : ℕ} (χ : DirichletCharacter ℂ M) :
    AnalyticOnNhd ℂ (DirichletCharacter.gammaFactor χ) {z : ℂ | 0 < z.re} :=
  DifferentiableOn.analyticOnNhd (fun z hz => by
    have hre : 0 < z.re + aχ χ := by linarith [show 0 < z.re from hz, (aχ_bounds χ).1]
    have hG : DifferentiableAt ℂ Complex.Gamma ((z + (aχ χ : ℂ)) / 2) :=
      Complex.differentiableAt_Gamma _ fun m h => by
        have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcp : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ (-(w + (aχ χ : ℂ)) / 2)) z :=
      ((differentiableAt_id.add_const _).neg.div_const 2).const_cpow (Or.inl (ofReal_ne_zero.mpr pi_ne_zero))
    have heq : DirichletCharacter.gammaFactor χ = fun w : ℂ => (π : ℂ) ^ (-(w + (aχ χ : ℂ)) / 2) * Complex.Gamma ((w + (aχ χ : ℂ)) / 2) :=
      funext fun w => by rw [gammaFactor_eq, Gammaℝ_def]
    rw [heq]
    exact (hcp.mul (hG.comp z ((differentiableAt_id.add_const _).div_const 2))).differentiableWithinAt)
    (isOpen_lt continuous_const continuous_re)

lemma char_inv_eq_conj {M : ℕ} (χ : DirichletCharacter ℂ M) (a : ZMod M) :
    χ⁻¹ a = conj (χ a) := by
  by_cases hu : IsUnit a
  · rw [MulChar.inv_apply_eq_inv']; exact Complex.inv_eq_conj (χ.unit_norm_eq_one hu.unit)
  · rw [χ⁻¹.map_nonunit hu, χ.map_nonunit hu, map_zero]

lemma aχ_inv {M : ℕ} (χ : DirichletCharacter ℂ M) : aχ χ⁻¹ = aχ χ := by
  classical
  have hiff : χ⁻¹.Even ↔ χ.Even := by
    simp only [DirichletCharacter.Even, char_inv_eq_conj]
    exact ⟨fun h => by simpa using congrArg conj h, fun h => by rw [h, map_one]⟩
  simp [aχ, hiff]

lemma prim_ne_one_or_eq_one {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ.IsPrimitive) :
    χ ≠ 1 ∨ M = 1 := by
  by_cases h1 : χ = 1
  · right; rw [DirichletCharacter.IsPrimitive, h1, DirichletCharacter.conductor_one] at hχ; exact hχ.symm
  · exact Or.inl h1

lemma prim_inv_ne_one_or_eq_one {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ.IsPrimitive) :
    χ⁻¹ ≠ 1 ∨ M = 1 := by
  rcases prim_ne_one_or_eq_one hχ with h | h
  · exact Or.inl fun h1 => h (by simpa using congrArg Inv.inv h1)
  · exact Or.inr h

lemma completedLFunction_eq_mul {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) {s : ℂ}
    (hre : 0 < s.re) (h0 : s ≠ 0) :
    DirichletCharacter.completedLFunction χ s =
      DirichletCharacter.gammaFactor χ s * DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl h0),
    mul_div_cancel₀ _ (gammaFactor_ne_zero χ hre)]

lemma completedLFunction_analyticOn_uhp {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction χ) {z : ℂ | 0 < z.im} :=
  DifferentiableOn.analyticOnNhd (fun z hz => by
    have hz' : 0 < z.im := hz
    have h0 : z ≠ 0 := fun h => by rw [h, zero_im] at hz'; exact lt_irrefl 0 hz'
    have h1 : z ≠ 1 := fun h => by rw [h, one_im] at hz'; exact lt_irrefl 0 hz'
    exact (DirichletCharacter.differentiableAt_completedLFunction χ z (Or.inl h0) (Or.inl h1)).differentiableWithinAt)
    (isOpen_lt continuous_const continuous_im)

lemma completedLFunction_ne_zero_of_one_le_re {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    {s : ℂ} (hre : 1 ≤ s.re) (h1 : s ≠ 1) : DirichletCharacter.completedLFunction χ s ≠ 0 := by
  have h0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre; linarith
  rw [completedLFunction_eq_mul χ (by linarith) h0]
  exact mul_ne_zero (gammaFactor_ne_zero χ (by linarith))
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr h1) hre)

lemma rootNumber_ne_zero {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ.IsPrimitive) :
    χ.rootNumber ≠ 0 := fun h0 => by
  have h1 := hχ.completedLFunction_one_sub (1 - (2 + I))
  rw [sub_sub_cancel, h0, mul_zero, zero_mul] at h1
  exact completedLFunction_ne_zero_of_one_le_re χ (by simp)
    (fun h => by have := congrArg im h; simp at this) h1

lemma completedLFunction_ne_zero_of_re_le_zero {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (hχ : χ.IsPrimitive) {s : ℂ} (hre : s.re ≤ 0) (him : 0 < s.im) :
    DirichletCharacter.completedLFunction χ s ≠ 0 := by
  have hfe := hχ.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel] at hfe
  rw [hfe]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hcp : (M : ℂ) ^ (1 - s - 1 / 2) ≠ 0 := by rw [cpow_def_of_ne_zero hM0]; exact Complex.exp_ne_zero _
  exact mul_ne_zero (mul_ne_zero hcp (rootNumber_ne_zero hχ))
    (completedLFunction_ne_zero_of_one_le_re χ⁻¹ (by simp; linarith)
      (fun h => by have := congrArg im h; simp at this; linarith))

lemma hasDerivAt_conj_conj {f : ℂ → ℂ} {f' z : ℂ} (hf : HasDerivAt f f' (conj z)) :
    HasDerivAt (fun w => conj (f (conj w))) (conj f') z := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hcont : ContinuousAt conj (0 : ℂ) := continuous_conj.continuousAt
  have hmap : Tendsto (fun t : ℂ => conj t) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => by simpa using ht)
  have hcomp := (continuous_conj.tendsto f').comp (hf.comp hmap)
  refine hcomp.congr fun t => ?_
  simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, conj_conj]

lemma LFunction_conj {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) {s : ℂ} (hs1 : s ≠ 1) :
    DirichletCharacter.LFunction χ⁻¹ (conj s) = conj (DirichletCharacter.LFunction χ s) := by
  let g : ℂ → ℂ := fun z => conj (DirichletCharacter.LFunction χ⁻¹ (conj z))
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hLa : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd (fun z hz => (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt) hU
  have hga : AnalyticOnNhd ℂ g ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd (fun z hz => by
      have hcz : conj z ≠ 1 := fun h => hz (by simpa using congrArg conj h)
      exact (hasDerivAt_conj_conj (DirichletCharacter.differentiableAt_LFunction χ⁻¹ (conj z) (Or.inl hcz)).hasDerivAt).differentiableAt.differentiableWithinAt) hU
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    dsimp only [g]
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz,
      DirichletCharacter.LFunction_eq_LSeries χ⁻¹ (by simpa using hz),
      LSeries, LSeries, ← conjCLE_apply, conjCLE.map_tsum]
    congr 1; ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term]
    · simp only [LSeries.term, hn0, ↓reduceIte, conjCLE_apply, map_div₀, char_inv_eq_conj, conj_conj]
      congr 1
      have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      rw [cpow_def_of_ne_zero hn, cpow_def_of_ne_zero hn, ← Complex.exp_conj, map_mul, conj_conj,
        ← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg n), conj_ofReal]
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
  have heq := hLa.eqOn_of_preconnected_of_eventuallyEq hga hpc (by simp) hev hs1
  simpa [g] using congrArg conj heq.symm

lemma Gammaℝ_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, show conj s / 2 = conj (s / 2) by simp [map_ofNat],
    Gamma_conj, cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_ne_zero),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_ne_zero), ← Complex.exp_conj, ← ofReal_log pi_pos.le]
  congr 2; simp [map_ofNat]

lemma completedLFunction_conj {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) {s : ℂ} (him : 0 < s.im) :
    DirichletCharacter.completedLFunction χ⁻¹ (conj s) = conj (DirichletCharacter.completedLFunction χ s) := by
  let H : Set ℂ := {z : ℂ | 0 < z.im}
  let g : ℂ → ℂ := fun z => conj (DirichletCharacter.completedLFunction χ⁻¹ (conj z))
  have hLa := completedLFunction_analyticOn_uhp χ
  have hga : AnalyticOnNhd ℂ g H := DifferentiableOn.analyticOnNhd (fun z hz => by
    have h0 : conj z ≠ 0 := fun h => by have := congrArg im h; simp at this; linarith [show 0 < z.im from hz]
    have h1 : conj z ≠ 1 := fun h => by have := congrArg im h; simp at this; linarith [show 0 < z.im from hz]
    exact (hasDerivAt_conj_conj (DirichletCharacter.differentiableAt_completedLFunction χ⁻¹ (conj z) (Or.inl h0) (Or.inl h1)).hasDerivAt).differentiableAt.differentiableWithinAt)
    (isOpen_lt continuous_const continuous_im)
  have hQopen : IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}) :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)
  have hev : DirichletCharacter.completedLFunction χ =ᶠ[𝓝 ((2 : ℂ) + I)] g := by
    filter_upwards [hQopen.mem_nhds (by simp : (2 : ℂ) + I ∈ {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im})] with z hz
    have hzr : 0 < z.re := hz.1; have hzi : 0 < z.im := hz.2
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_im] at hzi; linarith
    have hz1 : z ≠ 1 := fun h => by rw [h, one_im] at hzi; linarith
    have hcz0 : conj z ≠ 0 := fun h => hz0 (by simpa using congrArg conj h)
    dsimp only [g]
    rw [completedLFunction_eq_mul χ hzr hz0, completedLFunction_eq_mul χ⁻¹ (by simp [hzr]) hcz0,
      gammaFactor_eq, gammaFactor_eq, aχ_inv, show conj z + (aχ χ : ℂ) = conj (z + (aχ χ : ℂ)) by simp,
      Gammaℝ_conj, LFunction_conj χ hz1, map_mul, conj_conj, conj_conj]
  have hpc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  have heq := hLa.eqOn_of_preconnected_of_eventuallyEq hga hpc (by simp) hev him
  simpa [g] using congrArg conj heq.symm

lemma logDeriv_completedLFunction_sym {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (hχ : χ.IsPrimitive) {s : ℂ} (him : 0 < s.im)
    (hne : DirichletCharacter.completedLFunction χ s ≠ 0) :
    logDeriv (DirichletCharacter.completedLFunction χ) (1 - conj s) =
      -(Real.log (M : ℝ) : ℂ) - conj (logDeriv (DirichletCharacter.completedLFunction χ) s) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hM0 : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM_pos.ne'
  let w : ℂ := conj s
  have hw0 : w ≠ 0 := fun h => by have := congrArg im h; simp [w] at this; linarith
  have hw1 : w ≠ 1 := fun h => by have := congrArg im h; simp [w] at this; linarith
  have h1w0 : 1 - w ≠ 0 := fun h => by have := congrArg im h; simp [w] at this; linarith
  have h1w1 : 1 - w ≠ 1 := fun h => by have := congrArg im h; simp [w] at this; linarith
  have hd_lhs : HasDerivAt (DirichletCharacter.completedLFunction χ ∘ fun z => 1 - z)
      (-deriv (DirichletCharacter.completedLFunction χ) (1 - w)) w := by
    simpa using (DirichletCharacter.differentiableAt_completedLFunction χ (1 - w) (Or.inl h1w0) (Or.inl h1w1)).hasDerivAt.comp w ((hasDerivAt_id w).const_sub 1)
  have hld_lhs : logDeriv (fun z => DirichletCharacter.completedLFunction χ (1 - z)) w =
      -logDeriv (DirichletCharacter.completedLFunction χ) (1 - w) := by
    rw [logDeriv_apply, logDeriv_apply, show (fun z => DirichletCharacter.completedLFunction χ (1 - z)) =
      DirichletCharacter.completedLFunction χ ∘ fun z => 1 - z from rfl, hd_lhs.deriv, neg_div]
  have hd_fac : HasDerivAt (fun z : ℂ => (M : ℂ) ^ (z - 1 / 2) * χ.rootNumber)
      ((M : ℂ) ^ (w - 1 / 2) * (Real.log (M : ℝ) : ℂ) * χ.rootNumber) w := by
    have h1 := ((hasDerivAt_id w).sub_const (1 / 2 : ℂ)).const_cpow (c := (M : ℂ)) (Or.inl hM0)
    rw [← ofReal_natCast, ← ofReal_log hM_pos.le, mul_one] at h1
    exact h1.mul_const χ.rootNumber
  have hfac_ne : (M : ℂ) ^ (w - 1 / 2) * χ.rootNumber ≠ 0 :=
    mul_ne_zero (by rw [cpow_def_of_ne_zero hM0]; exact Complex.exp_ne_zero _) (rootNumber_ne_zero hχ)
  have hinv_ne : DirichletCharacter.completedLFunction χ⁻¹ w ≠ 0 := by
    rw [completedLFunction_conj χ him]; exact (map_ne_zero conj).mpr hne
  have hinv_d : DifferentiableAt ℂ (DirichletCharacter.completedLFunction χ⁻¹) w :=
    DirichletCharacter.differentiableAt_completedLFunction χ⁻¹ w (Or.inl hw0) (Or.inl hw1)
  have hld_rhs : logDeriv (fun z => ((M : ℂ) ^ (z - 1 / 2) * χ.rootNumber) * DirichletCharacter.completedLFunction χ⁻¹ z) w =
      (Real.log (M : ℝ) : ℂ) + logDeriv (DirichletCharacter.completedLFunction χ⁻¹) w := by
    rw [logDeriv_mul (f := fun z : ℂ => (M : ℂ) ^ (z - 1 / 2) * χ.rootNumber)
      (g := DirichletCharacter.completedLFunction χ⁻¹) w hfac_ne hinv_ne hd_fac.differentiableAt hinv_d,
      logDeriv_apply, hd_fac.deriv,
      show (M : ℂ) ^ (w - 1 / 2) * (Real.log (M : ℝ) : ℂ) * χ.rootNumber =
        ((M : ℂ) ^ (w - 1 / 2) * χ.rootNumber) * (Real.log (M : ℝ) : ℂ) by ring,
      mul_div_cancel_left₀ _ hfac_ne]
  have hconj_ld : logDeriv (DirichletCharacter.completedLFunction χ⁻¹) w =
      conj (logDeriv (DirichletCharacter.completedLFunction χ) s) := by
    have h0 : HasDerivAt (DirichletCharacter.completedLFunction χ⁻¹)
        (deriv (DirichletCharacter.completedLFunction χ⁻¹) w) (conj s) := hinv_d.hasDerivAt
    have h1 := hasDerivAt_conj_conj h0
    have hev : (fun z => conj (DirichletCharacter.completedLFunction χ⁻¹ (conj z))) =ᶠ[𝓝 s]
        DirichletCharacter.completedLFunction χ := by
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds him] with z hz
      rw [completedLFunction_conj χ hz, conj_conj]
    have hd_eq : deriv (DirichletCharacter.completedLFunction χ) s =
        conj (deriv (DirichletCharacter.completedLFunction χ⁻¹) w) := by
      rw [← hev.deriv_eq, h1.deriv]
    rw [logDeriv_apply, logDeriv_apply, hd_eq, completedLFunction_conj χ him, map_div₀, conj_conj]
  have hfe_eq : (fun z => DirichletCharacter.completedLFunction χ (1 - z)) =
      fun z => ((M : ℂ) ^ (z - 1 / 2) * χ.rootNumber) * DirichletCharacter.completedLFunction χ⁻¹ z :=
    funext hχ.completedLFunction_one_sub
  rw [hfe_eq, hld_rhs, hconj_ld] at hld_lhs
  linear_combination hld_lhs

lemma analyticOrderAt_completedLFunction_ne_top {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    {s : ℂ} (him : 0 < s.im) : analyticOrderAt (DirichletCharacter.completedLFunction χ) s ≠ ⊤ := fun htop =>
  completedLFunction_ne_zero_of_one_le_re χ (s := (2 : ℂ) + I) (by simp) (fun h => by have := congrArg im h; simp at this)
    ((completedLFunction_analyticOn_uhp χ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_im_gt 0).isPreconnected him (analyticOrderAt_eq_top.mp htop) (by simp))

lemma ord_completedLFunction_eq {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) {s : ℂ}
    (hre : 0 < s.re) (him : 0 < s.im) :
    analyticOrderNatAt (DirichletCharacter.completedLFunction χ) s =
      analyticOrderNatAt (DirichletCharacter.LFunction χ) s := by
  have hev : DirichletCharacter.completedLFunction χ =ᶠ[𝓝 s]
      (DirichletCharacter.gammaFactor χ) * (DirichletCharacter.LFunction χ) := by
    filter_upwards [((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)).mem_nhds ⟨hre, him⟩] with z hz
    have hzi : 0 < z.im := hz.2
    exact completedLFunction_eq_mul χ hz.1 (fun h => by rw [h, zero_im] at hzi; linarith)
  have h1 : s ≠ 1 := fun h => by rw [h, one_im] at him; linarith
  have hLa : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s :=
    DifferentiableOn.analyticAt (fun z hz => (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt)
      (isOpen_compl_singleton.mem_nhds h1)
  have hGa : AnalyticAt ℂ (DirichletCharacter.gammaFactor χ) s := gammaFactor_analyticOn χ s hre
  have hG0 : analyticOrderAt (DirichletCharacter.gammaFactor χ) s = 0 :=
    hGa.analyticOrderAt_eq_zero.mpr (gammaFactor_ne_zero χ hre)
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hGa hLa, hG0, zero_add]

lemma nontrivialZeros_LFunction_finite {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (hχ : χ.IsPrimitive) (a b : ℝ) : (nontrivialZeros (DirichletCharacter.LFunction χ) a b).Finite := by
  let K : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc a b
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  rcases prim_ne_one_or_eq_one hχ with hχ1 | rfl
  · let g := DirichletCharacter.LFunction χ
    have hga : AnalyticOnNhd ℂ g K := fun z _ => (DirichletCharacter.differentiable_LFunction hχ1).analyticAt z
    have hga_all : AnalyticOnNhd ℂ g univ := fun w _ => (DirichletCharacter.differentiable_LFunction hχ1).analyticAt w
    have hnt : ∀ z ∈ K, analyticOrderAt g z ≠ ⊤ := fun z _ htop =>
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (s := 2) (by norm_num)
        (hga_all.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z)
          (analyticOrderAt_eq_top.mp htop) (mem_univ 2))
    refine ((MeromorphicOn.divisor g K).finiteSupport hKc).subset fun z hz => ?_
    have hzK : z ∈ K := ⟨⟨hz.2.1.le, hz.2.2.1.le⟩, ⟨hz.2.2.2.1.le, hz.2.2.2.2⟩⟩
    rw [Function.mem_support, hga.meromorphicOn.divisor_apply hzK, (hga z hzK).meromorphicOrderAt_eq]
    intro h0
    have hord0 : analyticOrderAt g z = 0 := by
      cases ho : analyticOrderAt g z with
      | top => exact absurd ho (hnt z hzK)
      | coe n => rw [ho] at h0; exact_mod_cast (show (n : ℤ) = 0 from by simpa using h0)
    exact (hga z hzK).analyticOrderAt_eq_zero.mp hord0 hz.1
  · let g : ℂ → ℂ := fun s => s * (s - 1) * completedRiemannZeta₀ s + 1
    have hgd : Differentiable ℂ g :=
      ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add (differentiable_const 1)
    have hga : AnalyticOnNhd ℂ g K := fun z _ => hgd.analyticAt z
    have hga_all : AnalyticOnNhd ℂ g univ := fun w _ => hgd.analyticAt w
    have hg2 : g 2 ≠ 0 := by
      have h1 : g 2 = 2 * (2 - 1) * completedRiemannZeta 2 := by
        dsimp only [g]; rw [completedRiemannZeta_eq 2]; ring
      rw [h1, show completedRiemannZeta 2 = Gammaℝ 2 * riemannZeta 2 by
        rw [riemannZeta_def_of_ne_zero (by norm_num), mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by norm_num))]]
      exact mul_ne_zero (by norm_num) (mul_ne_zero (Gammaℝ_ne_zero_of_re_pos (by norm_num)) (riemannZeta_ne_zero_of_one_le_re (by norm_num)))
    have hnt : ∀ z ∈ K, analyticOrderAt g z ≠ ⊤ := fun z _ htop =>
      hg2 (hga_all.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z)
        (analyticOrderAt_eq_top.mp htop) (mem_univ 2))
    refine ((MeromorphicOn.divisor g K).finiteSupport hKc).subset fun z hz => ?_
    have hzK : z ∈ K := ⟨⟨hz.2.1.le, hz.2.2.1.le⟩, ⟨hz.2.2.2.1.le, hz.2.2.2.2⟩⟩
    have hgz : g z = 0 := by
      have hz0 : z ≠ 0 := fun h => by have := hz.2.1; rw [h, zero_re] at this; exact lt_irrefl 0 this
      have hz1 : z ≠ 1 := fun h => by have := hz.2.2.1; rw [h, one_re] at this; exact lt_irrefl 1 this
      have hζ0 : riemannZeta z = 0 := by simpa [DirichletCharacter.LFunction_modOne_eq] using hz.1
      dsimp only [g]
      rw [show z * (z - 1) * completedRiemannZeta₀ z + 1 = z * (z - 1) * completedRiemannZeta z by
          rw [completedRiemannZeta_eq z]; field_simp [hz0, sub_ne_zero.mpr hz1.symm]; ring,
        show completedRiemannZeta z = Gammaℝ z * riemannZeta z by rw [riemannZeta_def_of_ne_zero hz0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hz.2.1)],
        hζ0, mul_zero, mul_zero]
    rw [Function.mem_support, hga.meromorphicOn.divisor_apply hzK, (hga z hzK).meromorphicOrderAt_eq]
    intro h0
    have hord0 : analyticOrderAt g z = 0 := by
      cases ho : analyticOrderAt g z with
      | top => exact absurd ho (hnt z hzK)
      | coe n => rw [ho] at h0; exact_mod_cast (show (n : ℤ) = 0 from by simpa using h0)
    exact (hga z hzK).analyticOrderAt_eq_zero.mp hord0 hgz

lemma N_add {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ.IsPrimitive)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    N (DirichletCharacter.LFunction χ) a c =
      N (DirichletCharacter.LFunction χ) a b + N (DirichletCharacter.LFunction χ) b c := by
  unfold N Complex.zeroCountOn
  have hun : nontrivialZeros (DirichletCharacter.LFunction χ) a c =
      nontrivialZeros (DirichletCharacter.LFunction χ) a b ∪ nontrivialZeros (DirichletCharacter.LFunction χ) b c := by
    ext z; simp only [nontrivialZeros, mem_union, mem_ofPred_eq]; constructor
    · intro ⟨h0, h1, h2, h3, h4⟩
      rcases le_or_gt z.im b with h | h
      · exact Or.inl ⟨h0, h1, h2, h3, h⟩
      · exact Or.inr ⟨h0, h1, h2, h, h4⟩
    · rintro (⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩)
      · exact ⟨h0, h1, h2, h3, h4.trans hbc⟩
      · exact ⟨h0, h1, h2, hab.trans_lt h3, h4⟩
  have hdisj : Disjoint (nontrivialZeros (DirichletCharacter.LFunction χ) a b)
      (nontrivialZeros (DirichletCharacter.LFunction χ) b c) :=
    disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2.2.2.2 h2.2.2.2.1
  rw [hun, finsum_mem_union hdisj (nontrivialZeros_LFunction_finite hχ a b) (nontrivialZeros_LFunction_finite hχ b c)]

lemma N_mono {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ.IsPrimitive)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    N (DirichletCharacter.LFunction χ) a b ≤ N (DirichletCharacter.LFunction χ) a c := by
  rw [N_add hχ hab hbc]; exact Nat.le_add_right _ _

/- Section 2: Unified Abel Summation, Strip Bound, and Re(s) = 2 Bounds -/

lemma isPreconnected_rhp_sub_one : IsPreconnected ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) := by
  have htop : Convex ℝ {z : ℂ | 0 < z.re ∧ 0 < z.im} := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)
  have hbot : Convex ℝ {z : ℂ | 0 < z.re ∧ z.im < 0} := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)
  have hrt : Convex ℝ {z : ℂ | 1 < z.re} := convex_halfSpace_re_gt 1
  have hlt : Convex ℝ {z : ℂ | 0 < z.re ∧ z.re < 1} := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)
  have h1 : IsPreconnected ({z : ℂ | 1 < z.re} ∪ {z : ℂ | 0 < z.re ∧ 0 < z.im}) :=
    hrt.isPreconnected.union' ⟨(2 : ℂ) + I, by simp, by simp⟩ htop.isPreconnected
  have h2 : IsPreconnected (({z : ℂ | 1 < z.re} ∪ {z : ℂ | 0 < z.re ∧ 0 < z.im}) ∪ {z : ℂ | 0 < z.re ∧ z.im < 0}) :=
    h1.union' ⟨(2 : ℂ) - I, Or.inl (by simp), by simp⟩ hbot.isPreconnected
  have h3 : IsPreconnected ((({z : ℂ | 1 < z.re} ∪ {z : ℂ | 0 < z.re ∧ 0 < z.im}) ∪ {z : ℂ | 0 < z.re ∧ z.im < 0}) ∪ {z : ℂ | 0 < z.re ∧ z.re < 1}) :=
    h2.union' ⟨(1 / 2 : ℂ) + I, Or.inl (Or.inr (by simp)), by simp; norm_num⟩ hlt.isPreconnected
  have heq : ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) = ((({z : ℂ | 1 < z.re} ∪ {z : ℂ | 0 < z.re ∧ 0 < z.im}) ∪ {z : ℂ | 0 < z.re ∧ z.im < 0}) ∪ {z : ℂ | 0 < z.re ∧ z.re < 1}) := by
    ext z; simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff, mem_union]; constructor
    · intro ⟨hre, hne1⟩
      rcases lt_trichotomy z.re 1 with h | h | h
      · exact Or.inr ⟨hre, h⟩
      · rcases lt_trichotomy z.im 0 with hi | hi | hi
        · exact Or.inl (Or.inr ⟨hre, hi⟩)
        · exact absurd (Complex.ext (by simp [h]) (by simp [hi])) hne1
        · exact Or.inl (Or.inl (Or.inr ⟨hre, hi⟩))
      · exact Or.inl (Or.inl (Or.inl h))
    · rintro (((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact ⟨by linarith, fun h0 => by rw [h0, one_re] at h; exact lt_irrefl 1 h⟩
      · exact ⟨h1, fun h0 => by rw [h0, one_im] at h2; exact lt_irrefl 0 h2⟩
      · exact ⟨h1, fun h0 => by rw [h0, one_im] at h2; exact lt_irrefl 0 h2⟩
      · exact ⟨h1, fun h0 => by rw [h0, one_re] at h2; exact lt_irrefl 1 h2⟩
  rwa [heq]

lemma measurable_ofReal_cpow (w : ℂ) : Measurable (fun x : ℝ => (x : ℂ) ^ w) := by
  have h1 : (fun x : ℝ => (x : ℂ) ^ w) = fun x : ℝ => if x = 0 then (if w = 0 then 1 else 0) else cexp (Complex.log (x : ℂ) * w) := by
    ext x; by_cases hx : x = 0
    · by_cases hw : w = 0 <;> simp [hx, hw]
    · simp [hx, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx)]
  rw [h1]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Complex.continuous_exp.measurable.comp ((Complex.measurable_log.comp Complex.measurable_ofReal).mul measurable_const))

lemma norm_char_partialSum_le {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ1 : χ ≠ 1) (k : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 k, χ n‖ ≤ (M : ℝ) := by
  have hM1 : M ≠ 1 := fun h => by subst h; exact hχ1 (Subsingleton.elim χ 1)
  have hMpos : 0 < M := NeZero.pos M
  have hblock : ∀ a : ℕ, ∑ j ∈ Finset.range M, χ ((a + j : ℕ) : ZMod M) = 0 := fun a => by
    have h1 : ∑ j ∈ Finset.range M, χ ((a + j : ℕ) : ZMod M) = ∑ u : ZMod M, χ ((a : ZMod M) + u) := by
      refine Finset.sum_bij (fun j _ => (j : ZMod M)) (fun _ _ => Finset.mem_univ _)
        (fun x hx y hy h => by
          have := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hx), ZMod.val_natCast_of_lt (Finset.mem_range.mp hy)] at this)
        (fun u _ => ⟨u.val, Finset.mem_range.mpr u.val_lt, ZMod.natCast_zmod_val u⟩)
        (fun j _ => by push_cast; rfl)
    rw [h1, ← χ.sum_eq_zero_of_ne_one hχ1]
    exact Equiv.sum_comp (Equiv.addLeft (a : ZMod M)) (fun u => χ u)
  have hmul : ∀ q : ℕ, ∑ n ∈ Finset.range (M * q), χ ((n + 1 : ℕ) : ZMod M) = 0 := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
      convert hblock (M * q + 1) using 2 with j; congr 1; push_cast; ring
  have hIcc : ∑ n ∈ Finset.Icc 1 k, χ (n : ZMod M) = ∑ n ∈ Finset.range k, χ ((n + 1 : ℕ) : ZMod M) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]
  rw [hIcc, show k = M * (k / M) + k % M from (Nat.div_add_mod k M).symm, Finset.sum_range_add, hmul, zero_add]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x ∈ Finset.range (k % M), ‖χ ((M * (k / M) + x + 1 : ℕ) : ZMod M)‖
      ≤ ∑ _x ∈ Finset.range (k % M), (1 : ℝ) := Finset.sum_le_sum fun _ _ => χ.norm_le_one _
    _ = ((k % M : ℕ) : ℝ) := by simp
    _ ≤ (M : ℝ) := by exact_mod_cast (Nat.mod_lt k hMpos).le

lemma LFunction_eq_abel {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (hχ : χ ≠ 1 ∨ M = 1) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    let c : ℂ := by classical exact if χ = 1 then 1 else 0
    DirichletCharacter.LFunction χ s = c * (s / (s - 1)) +
      s * ∫ x in Ioi (1 : ℝ), ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) - c * (x : ℂ)) * (x : ℂ) ^ (-s - 1) := by
  classical
  dsimp only
  let c : ℂ := if χ = 1 then 1 else 0
  let S (x : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n
  let E (x : ℝ) : ℂ := S x - c * (x : ℂ)
  have hEm : Measurable E :=
    ((measurable_from_top (f := fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, χ n)).comp Nat.measurable_floor).sub
      (measurable_const.mul Complex.measurable_ofReal)
  have hEb : ∀ x : ℝ, 0 ≤ x → ‖E x‖ ≤ (M : ℝ) := fun x hx => by
    rcases hχ with hχ1 | rfl
    · simp only [E, c, hχ1, ↓reduceIte, zero_mul, sub_zero, S]
      exact norm_char_partialSum_le hχ1 ⌊x⌋₊
    · have h1 : χ = 1 := Subsingleton.elim χ 1
      have hS : S x = (⌊x⌋₊ : ℂ) := by
        dsimp only [S]
        have : ∀ n : ℕ, χ (n : ZMod 1) = 1 := fun n => congrFun DirichletCharacter.modOne_eq_one n
        simp [this]
      simp only [E, c, h1, ↓reduceIte, one_mul, hS]
      rw [show (⌊x⌋₊ : ℂ) - (x : ℂ) = -(((x - (⌊x⌋₊ : ℝ) : ℝ) : ℂ)) by push_cast; ring,
        norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx))]
      have := Nat.lt_floor_add_one x; push_cast; linarith
  let J (z : ℂ) : ℂ := ∫ x in Ioi (1 : ℝ), E x * (x : ℂ) ^ (-z - 1)
  let F (z : ℂ) : ℂ := c * (z / (z - 1)) + z * J z
  have hJi : ∀ z : ℂ, 0 < z.re → IntegrableOn (fun x : ℝ => E x * (x : ℂ) ^ (-z - 1)) (Ioi 1) := fun z hz =>
    ((integrableOn_Ioi_rpow_of_lt (a := -z.re - 1) (by linarith) one_pos).const_mul (M : ℝ)).mono'
      (hEm.mul (measurable_ofReal_cpow _)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
        have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        simpa using mul_le_mul_of_nonneg_right (hEb x hx0.le) (rpow_nonneg hx0.le _)))
  have hJd : ∀ z₀ : ℂ, 0 < z₀.re → DifferentiableAt ℂ J z₀ := fun z₀ hz₀ => by
    let σ := z₀.re
    have hball : ∀ z ∈ ball z₀ (σ / 2), σ / 2 < z.re := fun z hz => by
      have h1 : |z.re - z₀.re| < σ / 2 := (abs_re_le_norm (z - z₀) |> fun h => by simpa using h : |z.re - z₀.re| ≤ ‖z - z₀‖).trans_lt (by simpa [mem_ball, dist_eq_norm] using hz)
      linarith [(abs_lt.1 h1).1]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (1 : ℝ)))
      (F := fun z x => E x * (x : ℂ) ^ (-z - 1))
      (F' := fun z x => E x * (-(Complex.log (x : ℂ)) * (x : ℂ) ^ (-z - 1)))
      (bound := fun x : ℝ => (M : ℝ) * (4 / σ) * x ^ (-(σ / 4) - 1)) (ball_mem_nhds z₀ (by positivity : (0 : ℝ) < σ / 2))
      (Eventually.of_forall fun _ => (hEm.mul (measurable_ofReal_cpow _)).aestronglyMeasurable)
      (hJi z₀ hz₀)
      ((hEm.mul ((Complex.measurable_log.comp Complex.measurable_ofReal).neg.mul (measurable_ofReal_cpow _))).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx z hz => by
        have hx1 : 1 < x := hx; have hx0 : 0 < x := by linarith
        rw [norm_mul, norm_mul, norm_neg, ← ofReal_log hx0.le, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg hx1.le), Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        simp only [sub_re, neg_re, one_re]
        have hlog : Real.log x ≤ (4 / σ) * x ^ (σ / 4) := by
          have h1 : (σ / 4) * Real.log x ≤ Real.exp ((σ / 4) * Real.log x) := (Real.add_one_le_exp _).trans' (by linarith)
          rw [mul_comm (σ / 4), ← rpow_def_of_pos hx0] at h1; rw [div_mul_eq_mul_div, le_div_iff₀ hz₀]; linarith
        have hpow : x ^ (-z.re - 1) ≤ x ^ (-(σ / 2) - 1) := rpow_le_rpow_of_exponent_le hx1.le (by linarith [hball z hz])
        calc ‖E x‖ * (Real.log x * x ^ (-z.re - 1))
            ≤ (M : ℝ) * (Real.log x * x ^ (-z.re - 1)) := mul_le_mul_of_nonneg_right (hEb x hx0.le) (mul_nonneg (Real.log_nonneg hx1.le) (rpow_nonneg hx0.le _))
          _ ≤ (M : ℝ) * ((4 / σ) * x ^ (σ / 4) * x ^ (-(σ / 2) - 1)) := mul_le_mul_of_nonneg_left (mul_le_mul hlog hpow (rpow_nonneg hx0.le _) (by positivity)) (Nat.cast_nonneg M)
          _ = (M : ℝ) * (4 / σ) * x ^ (-(σ / 4) - 1) := by rw [mul_assoc, mul_assoc, ← rpow_add hx0]; congr 3; ring))
      ((integrableOn_Ioi_rpow_of_lt (a := -(σ / 4) - 1) (by linarith) one_pos).const_mul ((M : ℝ) * (4 / σ)))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx z _ => by
        have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
        simpa [mul_comm, mul_assoc, mul_left_comm] using
          ((by simpa using (hasDerivAt_id z).neg.sub_const 1 : HasDerivAt (fun w : ℂ => -w - 1) (-1) z).const_cpow
            (Or.inl (ofReal_ne_zero.mpr hx0.ne'))).const_mul (E x)))).2.differentiableAt
  have hFeq : ∀ z : ℂ, 1 < z.re → DirichletCharacter.LFunction χ z = F z := fun z hz => by
    have hz0 : 0 < z.re := by linarith
    have hz_ne0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; linarith
    have hz_ne1 : z - 1 ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
    have hc_cp : ∀ (a b : ℝ) (w : ℂ), 0 < a → a ≤ b → ContinuousOn (fun x : ℝ => (x : ℂ) ^ w) (uIcc a b) :=
      fun a b w ha hab x hx => by rw [uIcc_of_le hab] at hx; exact (Complex.continuousAt_ofReal_cpow_const x w (Or.inr (by linarith [hx.1]))).continuousWithinAt
    have hd_cp : ∀ (x : ℝ) (w : ℂ), 0 < x → HasDerivAt (fun t : ℝ => (t : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x :=
      fun x w hx => by simpa using (Complex.hasStrictDerivAt_cpow_const (x := (x : ℂ)) (c := w) (Or.inl (by simp [hx]))).hasDerivAt.comp_ofReal
    have hpow : ∀ N : ℕ, ∫ x in (1 : ℝ)..((N : ℝ) + 1), (x : ℂ) ^ (-z) = (1 - ((N : ℂ) + 1) ^ (1 - z)) / (z - 1) := fun N => by
      have hne : (1 - z) ≠ 0 := fun h => hz_ne1 (by linear_combination -h)
      have hd : ∀ x ∈ uIcc (1 : ℝ) ((N : ℝ) + 1), HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - z) / (1 - z)) ((x : ℂ) ^ (-z)) x := fun x hx => by
        rw [uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])] at hx
        have h1 := (hd_cp x (1 - z) (by linarith [hx.1])).div_const (1 - z)
        rwa [mul_div_cancel_left₀ _ hne, show (1 - z) - 1 = -z by ring] at h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_cp 1 (N + 1) (-z) one_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])).intervalIntegrable]
      simp only [ofReal_one, one_cpow, ofReal_add, ofReal_natCast]; field_simp [hne, hz_ne1]; ring
    have hstep : ∀ n : ℕ, 1 ≤ n → z * (∫ x in (n : ℝ)..((n : ℝ) + 1), E x * (x : ℂ) ^ (-z - 1)) =
        (∑ k ∈ Finset.Icc 1 n, χ k) * ((n : ℂ) ^ (-z) - ((n : ℂ) + 1) ^ (-z)) -
          c * z * ∫ x in (n : ℝ)..((n : ℝ) + 1), (x : ℂ) ^ (-z) := fun n hn => by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hcg : ∫ x in (n : ℝ)..((n : ℝ) + 1), E x * (x : ℂ) ^ (-z - 1) =
          ∫ x in (n : ℝ)..((n : ℝ) + 1), ((∑ k ∈ Finset.Icc 1 n, χ k) * (x : ℂ) ^ (-z - 1) - c * (x : ℂ) ^ (-z)) := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
          ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
        have hfl : ⌊x⌋₊ = n := (Nat.floor_eq_iff (by linarith [hx.1])).mpr ⟨hx.1, hx.2⟩
        have hxne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [hx.1])
        dsimp only [E, S]; rw [hfl, sub_mul, mul_assoc]
        have : (x : ℂ) * (x : ℂ) ^ (-z - 1) = (x : ℂ) ^ (-z) := by
          rw [show (x : ℂ) * (x : ℂ) ^ (-z - 1) = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (-z - 1) by rw [cpow_one],
            ← cpow_add _ _ hxne]; congr 1; ring
        rw [this]
      rw [hcg, intervalIntegral.integral_sub ((hc_cp n (n + 1) (-z - 1) hn0 (by linarith)).intervalIntegrable.const_mul _)
        ((hc_cp n (n + 1) (-z) hn0 (by linarith)).intervalIntegrable.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hftc : ∫ x in (n : ℝ)..((n : ℝ) + 1), (x : ℂ) ^ (-z - 1) = ((n : ℂ) ^ (-z) - ((n : ℂ) + 1) ^ (-z)) / z := by
        have hd : ∀ x ∈ uIcc (n : ℝ) ((n : ℝ) + 1), HasDerivAt (fun t : ℝ => -((t : ℂ) ^ (-z)) / z) ((x : ℂ) ^ (-z - 1)) x := fun x hx => by
          rw [uIcc_of_le (by linarith)] at hx
          have h1 := ((hd_cp x (-z) (by linarith [hx.1])).neg).div_const z
          rwa [show -(-z * (x : ℂ) ^ (-z - 1)) / z = (x : ℂ) ^ (-z - 1) by field_simp [hz_ne0]] at h1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_cp n (n + 1) (-z - 1) hn0 (by linarith)).intervalIntegrable]
        simp only [ofReal_add, ofReal_natCast, ofReal_one]; ring
      rw [hftc]; field_simp [hz_ne0]
    have hsum_N : ∀ N : ℕ, z * (∫ x in (1 : ℝ)..((N : ℝ) + 1), E x * (x : ℂ) ^ (-z - 1)) =
        (∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-z)) - (∑ k ∈ Finset.Icc 1 N, χ k) * ((N : ℂ) + 1) ^ (-z) -
          c * z * ((1 - ((N : ℂ) + 1) ^ (1 - z)) / (z - 1)) := fun N => by
      induction N with
      | zero => simp
      | succ N ih =>
        have hi : ∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable (fun x : ℝ => E x * (x : ℂ) ^ (-z - 1)) volume a b :=
          fun a b ha hab => (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ((hJi z hz0).mono_set fun x hx => by simp only [mem_Ioi]; linarith [hx.1])
        rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
            (hi 1 ((N : ℝ) + 1) le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) N]))
            (hi ((N : ℝ) + 1) ((N : ℝ) + 1 + 1) (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by linarith)),
          mul_add, ih]
        have hs := hstep (N + 1) (by omega); simp only [Nat.cast_add, Nat.cast_one] at hs
        have hp1 := hpow (N + 1); simp only [Nat.cast_add, Nat.cast_one] at hp1
        simp only [Nat.cast_add, Nat.cast_one]
        rw [hs, ← hpow N, ← hp1,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hc_cp 1 (N + 1) (-z) one_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])).intervalIntegrable
            (hc_cp (N + 1) (N + 1 + 1) (-z) (by positivity) (by linarith)).intervalIntegrable,
          Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
        push_cast; ring
    have hL : Tendsto (fun N : ℕ => z * ∫ x in (1 : ℝ)..((N : ℝ) + 1), E x * (x : ℂ) ^ (-z - 1)) atTop (𝓝 (z * J z)) :=
      (intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) (hJi z hz0) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul z
    have hpow0 : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (1 - z.re)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (1 - z.re)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - z.re))).congr fun _ => by rw [neg_neg]
      exact h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hR1 : Tendsto (fun N : ℕ => ((N : ℂ) + 1) ^ (1 - z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact hpow0.congr fun N => by
        rw [show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp
    have hR_tail : Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, χ k) * ((N : ℂ) + 1) ^ (-z)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun N => ?_) hpow0
      rw [norm_mul, show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp only [neg_re]
      have hS_le : ‖∑ k ∈ Finset.Icc 1 N, χ k‖ ≤ (N : ℝ) + 1 := by
        calc ‖∑ k ∈ Finset.Icc 1 N, χ k‖ ≤ ∑ k ∈ Finset.Icc 1 N, ‖χ k‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun _ _ => χ.norm_le_one _
          _ = (N : ℝ) := by simp
          _ ≤ (N : ℝ) + 1 := by linarith
      calc ‖∑ k ∈ Finset.Icc 1 N, χ k‖ * ((N : ℝ) + 1) ^ (-z.re)
          ≤ ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (-z.re) := mul_le_mul_of_nonneg_right hS_le (by positivity)
        _ = ((N : ℝ) + 1) ^ (1 - z.re) := by
            rw [show ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (-z.re) = ((N : ℝ) + 1) ^ (1 : ℝ) * ((N : ℝ) + 1) ^ (-z.re) by rw [rpow_one],
              ← rpow_add (by positivity), sub_eq_add_neg]
    have hR_sum : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-z)) atTop (𝓝 (DirichletCharacter.LFunction χ z)) := by
      have hhas : HasSum (LSeries.term (χ ·) z) (DirichletCharacter.LFunction χ z) := by
        rw [DirichletCharacter.LFunction_eq_LSeries χ hz]; exact (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz).hasSum
      rw [show (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, χ k * (k : ℂ) ^ (-z)) = fun N => ∑ k ∈ Finset.range (N + 1), LSeries.term (χ ·) z k from funext fun N => by
        induction N with
        | zero => simp [LSeries.term]
        | succ N ih =>
          rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
          simp [LSeries.term, cpow_neg, div_eq_mul_inv]]
      exact hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hlim := tendsto_nhds_unique (hL.congr hsum_N) ((hR_sum.sub hR_tail).sub (((tendsto_const_nhds.sub hR1).div_const (z - 1)).const_mul (c * z)))
    dsimp only [F]; rw [sub_zero, sub_zero] at hlim
    have : c * z * (1 / (z - 1)) = c * (z / (z - 1)) := by ring
    linear_combination -hlim - this
  have hUo : IsOpen ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  have hLa : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) := fun _ hz =>
    DifferentiableOn.analyticAt (fun w hw => (DirichletCharacter.differentiableAt_LFunction χ w (Or.inl hw.2)).differentiableWithinAt) (hUo.mem_nhds hz)
  have hFa : AnalyticOnNhd ℂ F ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) := fun _ hz =>
    DifferentiableOn.analyticAt (fun w hw => ((differentiableAt_const c).mul ((differentiableAt_id (𝕜 := ℂ)).div ((differentiableAt_id (𝕜 := ℂ)).sub_const 1) (sub_ne_zero.mpr hw.2)) |>.add
      ((differentiableAt_id (𝕜 := ℂ)).mul (hJd w hw.1))).differentiableWithinAt) (hUo.mem_nhds hz)
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] F :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)) hFeq
  exact (hLa.eqOn_of_preconnected_of_eventuallyEq hFa isPreconnected_rhp_sub_one ⟨by norm_num, by norm_num⟩ hev) ⟨hs, hs1⟩

lemma norm_LFunction_strip_le {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (hχ : χ ≠ 1 ∨ M = 1) {s : ℂ} (hre1 : 1 / 4 ≤ s.re) (hre2 : s.re ≤ 4) (him : 1 ≤ |s.im|) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (4 * (M : ℝ) + 1) * (|s.im| + 4) := by
  classical
  have hs1 : s ≠ 1 := fun h => by rw [h, one_im, abs_zero] at him; linarith
  have habel := LFunction_eq_abel hχ (by linarith) hs1
  dsimp only at habel; rw [habel]
  let c : ℂ := if χ = 1 then 1 else 0
  have hc_le : ‖c‖ ≤ 1 := by dsimp only [c]; split_ifs <;> simp
  have hs_norm : ‖s‖ ≤ |s.im| + 4 := by
    have h1 := norm_le_abs_re_add_abs_im s; rw [abs_of_pos (by linarith)] at h1; linarith
  have hden : 1 ≤ ‖s - 1‖ := by have := abs_im_le_norm (s - 1); simp at this; linarith
  have hterm1 : ‖c * (s / (s - 1))‖ ≤ ‖s‖ := by
    rw [norm_mul, norm_div]
    calc ‖c‖ * (‖s‖ / ‖s - 1‖) ≤ 1 * (‖s‖ / ‖s - 1‖) := mul_le_mul_of_nonneg_right hc_le (by positivity)
      _ = ‖s‖ / ‖s - 1‖ := one_mul _
      _ ≤ ‖s‖ := div_le_self (norm_nonneg s) hden
  have hEb : ∀ x : ℝ, 0 ≤ x → ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) - c * (x : ℂ)‖ ≤ (M : ℝ) := fun x hx => by
    rcases hχ with hχ1 | rfl
    · simp only [c, hχ1, ↓reduceIte, zero_mul, sub_zero]; exact norm_char_partialSum_le hχ1 ⌊x⌋₊
    · have h1 : χ = 1 := Subsingleton.elim χ 1
      have hS : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n = (⌊x⌋₊ : ℂ) := by
        have : ∀ n : ℕ, χ (n : ZMod 1) = 1 := fun n => congrFun DirichletCharacter.modOne_eq_one n
        simp [this]
      rw [hS]; simp only [c, h1, ↓reduceIte, one_mul]
      rw [show (⌊x⌋₊ : ℂ) - (x : ℂ) = -(((x - (⌊x⌋₊ : ℝ) : ℝ) : ℂ)) by push_cast; ring,
        norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx))]
      have := Nat.lt_floor_add_one x; push_cast; linarith
  have hint_le : ‖∫ x in Ioi (1 : ℝ), ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) - c * (x : ℂ)) * (x : ℂ) ^ (-s - 1)‖ ≤ 4 * (M : ℝ) := by
    have hdom : IntegrableOn (fun x : ℝ => (M : ℝ) * x ^ (-(5 / 4 : ℝ))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul (M : ℝ)
    calc ‖∫ x in Ioi (1 : ℝ), ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) - c * (x : ℂ)) * (x : ℂ) ^ (-s - 1)‖
        ≤ ∫ x in Ioi (1 : ℝ), ‖((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) - c * (x : ℂ)) * (x : ℂ) ^ (-s - 1)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (1 : ℝ), (M : ℝ) * x ^ (-(5 / 4 : ℝ)) := by
          refine setIntegral_mono_on (Integrable.norm ?_) hdom measurableSet_Ioi fun x hx => ?_
          · exact hdom.mono' (((measurable_from_top (f := fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, χ n)).comp Nat.measurable_floor |>.sub
                (measurable_const.mul Complex.measurable_ofReal)).mul (measurable_ofReal_cpow _)).aestronglyMeasurable
              ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
                have hx1 : 1 < x := hx; have hx0 : 0 < x := by linarith
                rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]; simp only [sub_re, neg_re, one_re]
                exact mul_le_mul (hEb x hx0.le) (rpow_le_rpow_of_exponent_le hx1.le (by linarith)) (rpow_nonneg hx0.le _) (Nat.cast_nonneg M)))
          · have hx1 : 1 < x := hx; have hx0 : 0 < x := by linarith
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]; simp only [sub_re, neg_re, one_re]
            exact mul_le_mul (hEb x hx0.le) (rpow_le_rpow_of_exponent_le hx1.le (by linarith)) (rpow_nonneg hx0.le _) (Nat.cast_nonneg M)
      _ = 4 * (M : ℝ) := by rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) one_pos]; norm_num; ring
  have htri := norm_add_le (c * (s / (s - 1))) (s * ∫ x in Ioi (1 : ℝ), ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) - c * (x : ℂ)) * (x : ℂ) ^ (-s - 1))
  rw [norm_mul s] at htri
  have : ‖s‖ * ‖∫ x in Ioi (1 : ℝ), ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) - c * (x : ℂ)) * (x : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (4 * (M : ℝ)) :=
    mul_le_mul_of_nonneg_left hint_le (norm_nonneg s)
  change ‖c * (s / (s - 1)) + s * ∫ x in Ioi (1 : ℝ), ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) - c * (x : ℂ)) * (x : ℂ) ^ (-s - 1)‖ ≤ _
  nlinarith [norm_nonneg s]

lemma re_LFunction_two_ge {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (t : ℝ) :
    1 / 4 ≤ (DirichletCharacter.LFunction χ ((2 : ℂ) + (t : ℂ) * I)).re := by
  let s : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hre : 1 < s.re := by simp [s]
  rw [DirichletCharacter.LFunction_eq_LSeries χ hre, LSeries]
  have hsum : Summable (LSeries.term (χ ·) s) := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hre
  have hsplit : ∑' n : ℕ, LSeries.term (χ ·) s n = 1 + ∑' k : ℕ, LSeries.term (χ ·) s (k + 2) := by
    have h1 := (hsum.comp_injective Nat.succ_injective).tsum_eq_zero_add
    simp only [Function.comp_apply, Nat.succ_eq_add_one] at h1
    rw [hsum.tsum_eq_zero_add, h1]; simp [LSeries.term, add_assoc]
  have hst : Summable (fun k : ℕ => (((k : ℝ) + 2) ^ 2)⁻¹) :=
    ((summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
      (fun a b (h : a + 2 = b + 2) => by omega)).congr fun k => by simp
  have htele : HasSum (fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 3))) (1 / 2) := by
    have h1 : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 3)) = 1 / 2 - 1 / ((N : ℝ) + 2) := fun N => by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, Nat.cast_succ]
        field_simp [show (N : ℝ) + 2 ≠ 0 by positivity, show (N : ℝ) + 1 + 2 ≠ 0 by positivity]; ring
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity)]
    simp_rw [h1]
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have htail_real : ∑' k : ℕ, (((k : ℝ) + 2) ^ 2)⁻¹ ≤ 3 / 4 := by
    rw [hst.tsum_eq_zero_add]
    have hle : ∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) + 2) ^ 2)⁻¹ ≤ ∑' k : ℕ, (1 : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
      refine (hst.comp_injective Nat.succ_injective).tsum_le_tsum (fun k => ?_) htele.summable
      rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    rw [htele.tsum_eq] at hle; norm_num at hle ⊢; linarith
  have htail_le : ‖∑' k : ℕ, LSeries.term (χ ·) s (k + 2)‖ ≤ 3 / 4 := by
    have hsn : Summable (fun k : ℕ => ‖LSeries.term (χ ·) s (k + 2)‖) := (summable_nat_add_iff 2).mpr hsum.norm
    refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum (fun k => ?_) hst).trans htail_real)
    have hk : k + 2 ≠ 0 := by omega
    simp only [LSeries.term, hk, ↓reduceIte, norm_div]
    rw [norm_natCast_cpow_of_pos (by omega : 0 < k + 2), show s.re = (2 : ℕ) by simp [s], rpow_natCast]
    exact (div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)).trans_eq (by push_cast; rw [one_div])
  rw [hsplit, add_re, one_re]; linarith [(abs_le.mp ((abs_re_le_norm _).trans htail_le)).1]

lemma norm_logDeriv_LFunction_two_le {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (t : ℂ) * I)‖ ≤ C := by
  have hsumΛ : Summable (fun n : ℕ => ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)).norm
  have hnn : 0 ≤ ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ :=
    tsum_nonneg fun _ => norm_nonneg _
  refine ⟨(∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖) + 1, by linarith, fun t => ?_⟩
  let s : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hre : 1 < s.re := by simp [s]
  have hld : logDeriv (DirichletCharacter.LFunction χ) s = -LSeries (fun k => χ k * (ArithmeticFunction.vonMangoldt k : ℂ)) s := by
    have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre
    rw [logDeriv_apply, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hre,
      DirichletCharacter.LFunction_eq_LSeries χ hre,
      show (fun k : ℕ => χ k * (ArithmeticFunction.vonMangoldt k : ℂ)) = (fun k : ℕ => χ k) * (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) from rfl,
      h1, neg_div, neg_neg]
  rw [hld, norm_neg, LSeries]
  have hsn : Summable (fun n : ℕ => ‖LSeries.term (fun k => χ k * (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hre).norm
  refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum (fun n => ?_) hsumΛ).trans (by linarith))
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [LSeries.term]
  · simp only [LSeries.term, hn0, ↓reduceIte, norm_div, norm_mul,
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), show s.re = (2 : ℂ).re by simp [s]]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)) (by positivity)

/- Section 3: Backlund's Jensen Argument-Change Bound -/

lemma divisor_eq_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hnt : ∀ u ∈ U, analyticOrderAt f u ≠ ⊤) {u : ℂ} (hu : u ∈ U) :
    MeromorphicOn.divisor f U u = (analyticOrderNatAt f u : ℤ) := by
  rw [hf.meromorphicOn.divisor_apply hu, (hf u hu).meromorphicOrderAt_eq]
  unfold analyticOrderNatAt
  cases ho : analyticOrderAt f u with
  | top => exact absurd ho (hnt u hu)
  | coe n => rfl

lemma divisor_ne_zero_iff_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hnt : ∀ u ∈ U, analyticOrderAt f u ≠ ⊤) {u : ℂ} :
    MeromorphicOn.divisor f U u ≠ 0 ↔ u ∈ U ∧ f u = 0 := by
  constructor
  · intro hne
    have hu : u ∈ U := (MeromorphicOn.divisor f U).supportWithinDomain hne
    rw [divisor_eq_of_analyticOnNhd hf hnt hu] at hne
    refine ⟨hu, ?_⟩; by_contra hfz
    exact hne (by unfold analyticOrderNatAt; rw [(hf u hu).analyticOrderAt_eq_zero.mpr hfz]; rfl)
  · rintro ⟨hu, hfz⟩
    rw [divisor_eq_of_analyticOnNhd hf hnt hu]; intro h0
    have hn0 : analyticOrderNatAt f u = 0 := Int.natCast_eq_zero.mp h0
    have ha0 : analyticOrderAt f u = 0 := by
      unfold analyticOrderNatAt at hn0
      cases ho : analyticOrderAt f u with
      | top => exact absurd ho (hnt u hu)
      | coe n => rw [ho] at hn0; simp at hn0; subst hn0; rfl
    exact (hf u hu).analyticOrderAt_eq_zero.mp ha0 hfz

lemma extract_zeros_on_open {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hnt : ∀ u ∈ U, analyticOrderAt f u ≠ ⊤) (hfin : (MeromorphicOn.divisor f U).support.Finite) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ z ∈ U, g z ≠ 0) ∧
      ∀ z ∈ U, f z = (∏ ρ ∈ hfin.toFinset, (z - ρ) ^ analyticOrderNatAt f ρ) * g z := by
  obtain ⟨g₀, hg₀_an, hg₀_ne, hg₀_eq⟩ :=
    hf.meromorphicOn.extract_zeros_poles (fun ⟨u, hu⟩ => by
      rw [(hf u hu).meromorphicOrderAt_eq]; intro htop; exact hnt u hu (by simpa using htop)) hfin
  refine ⟨g₀, hg₀_an, fun z hz => hg₀_ne ⟨z, hz⟩, fun z hz => ?_⟩
  let S := hfin.toFinset
  have hS_spec : ∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ U ∧ f ρ = 0 := fun ρ => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, divisor_ne_zero_iff_of_analyticOnNhd hf hnt]
  have hRHS_cont : ContinuousAt (fun w : ℂ => (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt f ρ) * g₀ w) z :=
    (continuous_finsetProd S fun ρ _ => (continuous_id.sub continuous_const).pow _).continuousAt.mul
      (hg₀_an z hz).continuousAt
  have hev_nhds : ∀ᶠ w in 𝓝[≠] z, f w = (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt f ρ) * g₀ w := by
    have hmem := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hg₀_eq) z hz
    filter_upwards [hmem, nhdsWithin_le_nhds (hU.mem_nhds hz)] with w hw hwU
    rcases hw with hw | hw
    · change f w = _ at hw
      rw [hw, Pi.smul_apply', smul_eq_mul]; congr 1
      have hmul_sub : Function.mulSupport (fun u => (fun x : ℂ => x - u) ^ MeromorphicOn.divisor f U u) ⊆ S := by
        intro u hu; rw [Function.mem_mulSupport] at hu; rw [Finset.mem_coe, hS_spec]
        by_contra hnot
        have h0 : MeromorphicOn.divisor f U u = 0 := by
          by_contra hne; exact hnot ((divisor_ne_zero_iff_of_analyticOnNhd hf hnt).mp hne)
        rw [h0, zpow_zero] at hu; exact hu rfl
      rw [finprod_eq_prod_of_mulSupport_subset _ hmul_sub, Finset.prod_apply]
      refine Finset.prod_congr rfl fun ρ hρ => by simp [divisor_eq_of_analyticOnNhd hf hnt ((hS_spec ρ).mp hρ).1]
    · exact False.elim (hw hwU)
  exact tendsto_nhds_unique ((hf z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hRHS_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev_nhds.mono fun _ h => h.symm))

lemma logDeriv_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hd : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) (hne : ∀ i ∈ s, f i z ≠ 0) :
    logDeriv (fun w => ∏ i ∈ s, f i w) z = ∑ i ∈ s, logDeriv (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logDeriv_apply]
  | insert a t ha ih =>
    have heq : (fun w => ∏ i ∈ insert a t, f i w) = fun w => f a w * ∏ i ∈ t, f i w :=
      funext fun w => Finset.prod_insert ha
    rw [heq, logDeriv_mul (f := f a) (g := fun w => ∏ i ∈ t, f i w) z (hne a (Finset.mem_insert_self a t))
      (Finset.prod_ne_zero_iff.mpr fun i hi => hne i (Finset.mem_insert_of_mem hi))
      (hd a (Finset.mem_insert_self a t)) (DifferentiableAt.fun_finsetProd fun i hi => hd i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hd i (Finset.mem_insert_of_mem hi)) (fun i hi => hne i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

lemma backlund_interval_bound {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (Z : Finset ℝ)
    (hseg : ∀ u v, a ≤ u → u < v → v ≤ b → (∀ x ∈ Ioo u v, x ∉ Z) → |∫ x in u..v, f x| ≤ π) :
    |∫ x in a..b, f x| ≤ (((Z.filter (fun x => x ∈ Ioo a b)).card : ℝ) + 1) * π := by
  classical
  suffices h : ∀ k : ℕ, ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      (Z.filter (fun x => x ∈ Ioo u v)).card = k → |∫ x in u..v, f x| ≤ ((k : ℝ) + 1) * π from
    h _ a b le_rfl hab le_rfl rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u v hu huv hv hcard
    rcases huv.eq_or_lt with rfl | hlt
    · simp; positivity
    · by_cases hempty : (Z.filter (fun x => x ∈ Ioo u v)).Nonempty
      · obtain ⟨c, hc⟩ := hempty
        obtain ⟨hcZ, hcu, hcv⟩ := Finset.mem_filter.mp hc
        let S1 := Z.filter (fun x => x ∈ Ioo u c)
        let S2 := Z.filter (fun x => x ∈ Ioo c v)
        have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun x h1 h2 =>
          lt_asymm (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1
        have hsub : S1 ∪ S2 ⊆ (Z.filter (fun x => x ∈ Ioo u v)).erase c := fun x hx => by
          rcases Finset.mem_union.mp hx with h1 | h2
          · obtain ⟨hxZ, h1, h2⟩ := Finset.mem_filter.mp h1
            exact Finset.mem_erase.mpr ⟨h2.ne, Finset.mem_filter.mpr ⟨hxZ, h1, h2.trans hcv⟩⟩
          · obtain ⟨hxZ, h1, h2⟩ := Finset.mem_filter.mp h2
            exact Finset.mem_erase.mpr ⟨h1.ne', Finset.mem_filter.mpr ⟨hxZ, hcu.trans h1, h2⟩⟩
        have hsum_card : S1.card + S2.card + 1 ≤ k := by
          have h1 : (S1 ∪ S2).card ≤ ((Z.filter (fun x => x ∈ Ioo u v)).erase c).card := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hc, hcard] at h1
          have hkpos : 1 ≤ k := by rw [← hcard]; exact Finset.card_pos.mpr ⟨c, hc⟩
          omega
        have hint1 : IntervalIntegrable f volume u c :=
          (hcont.mono fun x hx => by rw [uIcc_of_le hcu.le] at hx; exact ⟨hu.trans hx.1, hx.2.trans (hcv.le.trans hv)⟩).intervalIntegrable
        have hint2 : IntervalIntegrable f volume c v :=
          (hcont.mono fun x hx => by rw [uIcc_of_le hcv.le] at hx; exact ⟨(hu.trans hcu.le).trans hx.1, hx.2.trans hv⟩).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
        have hb1 := ih S1.card (by omega) u c hu hcu.le (hcv.le.trans hv) rfl
        have hb2 := ih S2.card (by omega) c v (hu.trans hcu.le) hcv.le hv rfl
        have hcast : (S1.card : ℝ) + (S2.card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hsum_card
        calc |(∫ x in u..c, f x) + ∫ x in c..v, f x|
            ≤ |∫ x in u..c, f x| + |∫ x in c..v, f x| := abs_add_le _ _
          _ ≤ ((S1.card : ℝ) + 1) * π + ((S2.card : ℝ) + 1) * π := add_le_add hb1 hb2
          _ = ((S1.card : ℝ) + (S2.card : ℝ) + 2) * π := by ring
          _ ≤ ((k : ℝ) + 1) * π := by nlinarith [pi_pos]
      · rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hno : ∀ x ∈ Ioo u v, x ∉ Z := fun x hx hxZ => by
          have : x ∈ Z.filter (fun y => y ∈ Ioo u v) := Finset.mem_filter.mpr ⟨hxZ, hx⟩
          rw [hempty] at this; exact Finset.notMem_empty x this
        calc |∫ x in u..v, f x| ≤ π := hseg u v hu hlt hv hno
          _ ≤ ((k : ℝ) + 1) * π := by nlinarith [pi_pos, Nat.cast_nonneg (α := ℝ) k]

lemma backlund_subinterval_le {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    {T u v : ℝ} (hT : 3 ≤ T) (hu : 1 / 2 ≤ u) (huv : u < v) (hv : v ≤ 2)
    (hne : ∀ x ∈ Icc (1 / 2 : ℝ) 2, DirichletCharacter.LFunction χ ((x : ℂ) + (T : ℂ) * I) ≠ 0)
    (hre_ne : ∀ x ∈ Ioo u v, (DirichletCharacter.LFunction χ ((x : ℂ) + (T : ℂ) * I)).re ≠ 0) :
    |∫ x in u..v, (logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I)).im| ≤ π := by
  let Lt (x : ℝ) : ℂ := DirichletCharacter.LFunction χ ((x : ℂ) + (T : ℂ) * I)
  let φ (x : ℝ) : ℝ := (logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I)).im
  have hLa : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | z ≠ 1} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt) isOpen_ne
  have hne1 : ∀ x : ℝ, (x : ℂ) + (T : ℂ) * I ≠ 1 := fun x h => by have := congrArg im h; simp at this; linarith
  have hLc : Continuous Lt := hLa.continuousOn.comp_continuous (by fun_prop) hne1
  have hldc : ContinuousOn (fun x : ℝ => logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I)) (Icc (1 / 2) 2) :=
    (hLa.deriv.continuousOn.comp (by fun_prop) fun x _ => hne1 x).div hLc.continuousOn hne
  let m := (u + v) / 2
  have hm : m ∈ Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  let sgn : ℝ := if 0 < (Lt m).re then 1 else -1
  have hsgn_ne : (sgn : ℂ) ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
  let g (x : ℝ) : ℂ := (sgn : ℂ) * Lt x
  have hgm : 0 < (g m).re := by
    dsimp only [g, sgn, Lt]; split_ifs with h0
    · simpa using h0
    · have := lt_of_le_of_ne (not_lt.mp h0) (hre_ne m hm); simp; linarith
  have hg_pos : ∀ x ∈ Ioo u v, 0 < (g x).re := fun x hx => by
    by_contra hle; push Not at hle
    have hsub : uIcc x m ⊆ Ioo u v := fun y hy => by
      rcases le_total x m with h | h
      · rw [uIcc_of_le h] at hy; exact ⟨hx.1.trans_le hy.1, hy.2.trans_lt hm.2⟩
      · rw [uIcc_of_ge h] at hy; exact ⟨hm.1.trans_le hy.1, hy.2.trans_lt hx.2⟩
    have hgc : Continuous (fun t => (g t).re) := continuous_re.comp (continuous_const.mul hLc)
    obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc hgc.continuousOn (show (0 : ℝ) ∈ uIcc _ _ from by
      rw [uIcc_of_le (hle.trans hgm.le)]; exact ⟨hle, hgm.le⟩)
    have hne0 : (g y).re ≠ 0 := by dsimp only [g, sgn, Lt]; split_ifs <;> simp [hre_ne y (hsub hy)]
    exact hne0 hy0
  have hinner : ∀ δ : ℝ, 0 < δ → u + δ < v - δ → |∫ x in (u + δ)..(v - δ), φ x| ≤ π := fun δ hδ hlt => by
    have hftc : ∀ x ∈ uIcc (u + δ) (v - δ), HasDerivAt (fun t => Complex.log (g t))
        (logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I)) x := fun x hx => by
      rw [uIcc_of_le hlt.le] at hx
      have h1 : HasDerivAt g ((sgn : ℂ) * deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I)) x := by
        simpa using (((DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl (hne1 x))).hasDerivAt.comp (x : ℂ)
          ((hasDerivAt_id (x : ℂ)).add_const ((T : ℂ) * I))).comp_ofReal).const_mul (sgn : ℂ)
      have h2 := ((hasDerivAt_log (Or.inl (hg_pos x ⟨by linarith [hx.1], by linarith [hx.2]⟩))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x h1
      change HasDerivAt _ (((sgn : ℂ) * deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I)) * (g x)⁻¹) x at h2
      rwa [show ((sgn : ℂ) * deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I)) * (g x)⁻¹ =
        logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I) by dsimp only [g, Lt]; rw [logDeriv_apply]; field_simp [hsgn_ne]] at h2
    have hc : IntervalIntegrable (fun x : ℝ => logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I)) volume (u + δ) (v - δ) :=
      (hldc.mono fun x hx => by rw [uIcc_of_le hlt.le] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩).intervalIntegrable
    have hcomm := imCLM.intervalIntegral_comp_comm hc; simp only [imCLM_apply] at hcomm
    have him : ∫ x in (u + δ)..(v - δ), φ x = (g (v - δ)).arg - (g (u + δ)).arg := by
      dsimp only [φ]; rw [hcomm, intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hc]; simp [Complex.log_im]
    rw [him]
    linarith [abs_sub (g (v - δ)).arg (g (u + δ)).arg,
      abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hg_pos (v - δ) ⟨by linarith, by linarith⟩)),
      abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hg_pos (u + δ) ⟨by linarith, by linarith⟩))]
  have himc : ContinuousOn φ (Icc u v) := continuous_im.comp_continuousOn (hldc.mono fun x hx => ⟨hu.trans hx.1, hx.2.trans hv⟩)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn himc
  let K' : ℝ := max K 0
  have hK' : ∀ x ∈ Icc u v, |φ x| ≤ K' := fun x hx => (hK x hx).trans (le_max_left K 0)
  have hseg : ∀ a b, u ≤ a → a ≤ b → b ≤ v → |∫ x in a..b, φ x| ≤ K' * (b - a) := fun a b ha hab hb => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := K') (f := φ)
        fun x hx => by rw [uIoc_of_le hab] at hx; rw [Real.norm_eq_abs]; exact hK' x ⟨ha.trans hx.1.le, hx.2.trans hb⟩
  have hint : ∀ a b, u ≤ a → a ≤ b → b ≤ v → IntervalIntegrable φ volume a b := fun a b ha hab hb =>
    (himc.mono fun x hx => by rw [uIcc_of_le hab] at hx; exact ⟨ha.trans hx.1, hx.2.trans hb⟩).intervalIntegrable (μ := volume)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ : ℝ := min ((v - u) / 4) (ε / (4 * (K' + 1)))
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hlt : u + δ < v - δ := by linarith [min_le_left ((v - u) / 4) (ε / (4 * (K' + 1)))]
  have hKδ : K' * δ ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (le_max_right K 0)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [le_max_right K 0]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint u (v - δ) le_rfl (by linarith) (by linarith)) (hint (v - δ) v (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hint u (u + δ) le_rfl (by linarith) (by linarith)) (hint (u + δ) (v - δ) (by linarith) hlt.le (by linarith))]
  have hbl := hseg u (u + δ) le_rfl (by linarith) (by linarith); rw [add_sub_cancel_left] at hbl
  have hbr := hseg (v - δ) v (by linarith) (by linarith) le_rfl; rw [sub_sub_cancel] at hbr
  linarith [abs_add_le ((∫ x in u..(u + δ), φ x) + ∫ x in (u + δ)..(v - δ), φ x) (∫ x in (v - δ)..v, φ x),
    abs_add_le (∫ x in u..(u + δ), φ x) (∫ x in (u + δ)..(v - δ), φ x), hinner δ hδ hlt]

lemma backlund_horiz_bound {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ.IsPrimitive) :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ T : ℝ, 3 ≤ T →
      (∀ x ∈ Icc (1 / 2 : ℝ) 2, DirichletCharacter.LFunction χ ((x : ℂ) + (T : ℂ) * I) ≠ 0) →
      |∫ x in (1 / 2 : ℝ)..2, (logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I)).im| ≤ C_B * Real.log (T + 2) := by
  classical
  let L : ℝ := Real.log ((7 / 4 : ℝ) / (3 / 2))
  have hL : 0 < L := Real.log_pos (by norm_num)
  let K_M : ℝ := max 0 (Real.log (4 * (4 * (M : ℝ) + 1))) + 4
  have hK_M : 0 < K_M := by dsimp only [K_M]; linarith [le_max_left (0 : ℝ) (Real.log (4 * (4 * (M : ℝ) + 1)))]
  refine ⟨(K_M / L + 1) * π, by positivity, fun T hT hne => ?_⟩
  let B : Set ℂ := closedBall (2 : ℂ) (7 / 4)
  let f : ℂ → ℂ := fun z => (DirichletCharacter.LFunction χ (z + (T : ℂ) * I) + DirichletCharacter.LFunction χ⁻¹ (z - (T : ℂ) * I)) / 2
  have hR : (0 : ℝ) < 7 / 4 := by norm_num
  have hne1 : ∀ z ∈ ball (2 : ℂ) (15 / 8), z + (T : ℂ) * I ≠ 1 ∧ z - (T : ℂ) * I ≠ 1 := fun z hz => by
    have him : |z.im| < 15 / 8 := by simpa [mem_ball, dist_eq_norm] using (abs_im_le_norm (z - 2)).trans_lt (by simpa [mem_ball, dist_eq_norm] using hz)
    exact ⟨fun h => by have := congrArg im h; simp at this; linarith [(abs_lt.mp him).1],
      fun h => by have := congrArg im h; simp at this; linarith [(abs_lt.mp him).2]⟩
  have hf15 : AnalyticOnNhd ℂ f (ball (2 : ℂ) (15 / 8)) :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (((DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl (hne1 z hz).1)).comp z (differentiableAt_id.add_const _)).add
       ((DirichletCharacter.differentiableAt_LFunction χ⁻¹ _ (Or.inl (hne1 z hz).2)).comp z (differentiableAt_id.sub_const _))).div_const 2 |>.differentiableWithinAt) isOpen_ball
  have hf_an : AnalyticOnNhd ℂ f B := hf15.mono (closedBall_subset_ball (by norm_num))
  have hf_real : ∀ x : ℝ, f (x : ℂ) = ((DirichletCharacter.LFunction χ ((x : ℂ) + (T : ℂ) * I)).re : ℂ) := fun x => by
    let s : ℂ := (x : ℂ) + (T : ℂ) * I
    have hconj : (x : ℂ) - (T : ℂ) * I = conj s := by apply Complex.ext <;> simp [s]
    have hs1 : s ≠ 1 := fun h => by have := congrArg im h; simp [s] at this; linarith
    dsimp only [f]; change (DirichletCharacter.LFunction χ s + DirichletCharacter.LFunction χ⁻¹ ((x : ℂ) - (T : ℂ) * I)) / 2 = _
    rw [hconj, LFunction_conj χ hs1, add_conj]; simp [s]
  have hf2_ge : 1 / 4 ≤ ‖f 2‖ := by
    rw [show f 2 = ((DirichletCharacter.LFunction χ ((2 : ℂ) + (T : ℂ) * I)).re : ℂ) by simpa using hf_real 2,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [re_LFunction_two_ge χ T])]
    exact re_LFunction_two_ge χ T
  have hf2_ne : f 2 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hf_nt : ∀ u ∈ B, analyticOrderAt f u ≠ ⊤ := fun u hu htop =>
    hf2_ne (hf15.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (2 : ℂ) (15 / 8)).isPreconnected
      (closedBall_subset_ball (by norm_num) hu) (analyticOrderAt_eq_top.mp htop) (mem_ball_self (by norm_num)))
  let g : ℂ → ℂ := fun z => f z / f 2
  have hg_an : AnalyticOnNhd ℂ g B := hf_an.div analyticOnNhd_const fun _ _ => hf2_ne
  have hg_mero : MeromorphicOn g B := hg_an.meromorphicOn
  have hJ := (by rw [abs_of_pos hR]; exact hg_mero : MeromorphicOn g (closedBall (2 : ℂ) |(7 / 4 : ℝ)|)).circleAverage_log_norm (by norm_num : (7 / 4 : ℝ) ≠ 0)
  have hg2 : MeromorphicOn.divisor g B 2 = 0 := by
    rw [hg_mero.divisor_apply (mem_closedBall_self hR.le), (hg_an 2 (mem_closedBall_self hR.le)).meromorphicOrderAt_eq,
      (hg_an 2 (mem_closedBall_self hR.le)).analyticOrderAt_eq_zero.mpr (by simp [g, hf2_ne])]; rfl
  have hval0 : Real.log ‖meromorphicTrailingCoeffAt g 2‖ = 0 := by
    rw [(hg_an 2 (mem_closedBall_self hR.le)).meromorphicTrailingCoeffAt_of_ne_zero (by simp [g, hf2_ne])]; simp [g, hf2_ne]
  have hlog1 : 1 ≤ Real.log (T + 2) := by
    have := exp_one_lt_d9; rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have havg_le : circleAverage (fun z => Real.log ‖g z‖) 2 (7 / 4) ≤ K_M * Real.log (T + 2) :=
    circleAverage_mono_on_of_le_circle
      ((show MeromorphicOn g (sphere (2 : ℂ) |(7 / 4 : ℝ)|) from fun z hz => hg_mero z (sphere_subset_closedBall (abs_of_pos hR ▸ hz))).circleIntegrable_log_norm)
      fun z hz => by
        by_cases hgz : g z = 0
        · rw [hgz, norm_zero, Real.log_zero]; nlinarith
        · have hd : ‖z - 2‖ ≤ 7 / 4 := by
            have := sphere_subset_closedBall (abs_of_pos hR ▸ hz); simpa [mem_closedBall, dist_eq_norm] using this
          have hre := abs_le.mp (show |z.re - 2| ≤ 7 / 4 by simpa using (abs_re_le_norm _).trans hd)
          have him := abs_le.mp (show |z.im| ≤ 7 / 4 by simpa using (abs_im_le_norm (z - 2)).trans hd)
          have hz1 : ‖DirichletCharacter.LFunction χ (z + (T : ℂ) * I)‖ ≤ (4 * (M : ℝ) + 1) * (T + 6) :=
            (norm_LFunction_strip_le (prim_ne_one_or_eq_one hχ) (by simp; linarith) (by simp; linarith) (by simp; rw [abs_of_pos (by linarith)]; linarith)).trans
              (by simp; rw [abs_of_pos (by linarith)]; nlinarith [Nat.cast_nonneg (α := ℝ) M])
          have hz2 : ‖DirichletCharacter.LFunction χ⁻¹ (z - (T : ℂ) * I)‖ ≤ (4 * (M : ℝ) + 1) * (T + 6) :=
            (norm_LFunction_strip_le (prim_inv_ne_one_or_eq_one hχ) (by simp; linarith) (by simp; linarith) (by simp; rw [abs_of_neg (by linarith)]; linarith)).trans
              (by simp; rw [abs_of_neg (by linarith)]; nlinarith [Nat.cast_nonneg (α := ℝ) M])
          have hf_bd : ‖f z‖ ≤ (4 * (M : ℝ) + 1) * (T + 6) := by
            dsimp only [f]; rw [norm_div, Complex.norm_ofNat]
            linarith [norm_add_le (DirichletCharacter.LFunction χ (z + (T : ℂ) * I)) (DirichletCharacter.LFunction χ⁻¹ (z - (T : ℂ) * I))]
          have hg_bd : ‖g z‖ ≤ (4 * (4 * (M : ℝ) + 1)) * (T + 2) ^ 4 := by
            have h1 : ‖g z‖ ≤ (4 * (4 * (M : ℝ) + 1)) * (T + 6) := by
              dsimp only [g]; rw [norm_div]
              exact (div_le_div₀ (by positivity) hf_bd (by norm_num) hf2_ge).trans_eq (by ring)
            have hsq : 25 ≤ (T + 2) ^ 2 := by nlinarith
            have h4 : 25 * (T + 2) ^ 2 ≤ (T + 2) ^ 4 := by nlinarith
            have hT6 : T + 6 ≤ (T + 2) ^ 4 := by nlinarith
            exact h1.trans (mul_le_mul_of_nonneg_left hT6 (by positivity))
          calc Real.log ‖g z‖ ≤ Real.log ((4 * (4 * (M : ℝ) + 1)) * (T + 2) ^ 4) := Real.log_le_log (norm_pos_iff.mpr hgz) hg_bd
            _ = Real.log (4 * (4 * (M : ℝ) + 1)) + 4 * Real.log (T + 2) := by
                rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
            _ ≤ K_M * Real.log (T + 2) := by dsimp only [K_M]; nlinarith [le_max_right (0 : ℝ) (Real.log (4 * (4 * (M : ℝ) + 1))), le_max_left (0 : ℝ) (Real.log (4 * (4 * (M : ℝ) + 1)))]
  have hdiv_eq : ∀ u : ℂ, MeromorphicOn.divisor g B u = MeromorphicOn.divisor f B u := fun u => by
    by_cases hu : u ∈ B
    · rw [hg_mero.divisor_apply hu, hf_an.meromorphicOn.divisor_apply hu,
        show g = (fun _ : ℂ => (f 2)⁻¹) * f by ext z; simp [g, div_eq_inv_mul],
        meromorphicOrderAt_mul analyticAt_const.meromorphicAt (hf_an u hu).meromorphicAt,
        analyticAt_const.meromorphicOrderAt_eq, analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero hf2_ne)]; simp
    · rw [show MeromorphicOn.divisor g B u = 0 by by_contra h; exact hu ((MeromorphicOn.divisor g B).supportWithinDomain h),
        show MeromorphicOn.divisor f B u = 0 by by_contra h; exact hu ((MeromorphicOn.divisor f B).supportWithinDomain h)]
  let S74 := ((MeromorphicOn.divisor f B).finiteSupport (isCompact_closedBall _ _)).toFinset
  let S32 := S74.filter (fun u => u ∈ closedBall (2 : ℂ) (3 / 2))
  let w (u : ℂ) : ℝ := (MeromorphicOn.divisor g B u : ℝ) * Real.log ((7 / 4 : ℝ) * ‖(2 : ℂ) - u‖⁻¹)
  have hS32_card : (S32.card : ℝ) ≤ (K_M / L) * Real.log (T + 2) := by
    have hsup : Function.support w ⊆ S74 := fun u hu => by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]; intro h0; exact hu (by simp [w, hdiv_eq u, h0])
    rw [abs_of_pos hR, hg2, Int.cast_zero, zero_mul, hval0, add_zero, add_zero, finsum_eq_sum_of_support_subset _ hsup] at hJ
    have hinfo : ∀ u ∈ S74, u ∈ B ∧ 0 < ‖(2 : ℂ) - u‖ ∧ ‖(2 : ℂ) - u‖ ≤ 7 / 4 ∧ (1 : ℝ) ≤ (MeromorphicOn.divisor g B u : ℝ) := fun u hu => by
      have hd : MeromorphicOn.divisor f B u ≠ 0 := Function.mem_support.mp ((Set.Finite.mem_toFinset _).mp hu)
      have hm := (divisor_ne_zero_iff_of_analyticOnNhd hf_an hf_nt).mp hd
      have hpos : 0 < ‖(2 : ℂ) - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm fun h => hf2_ne (h ▸ hm.2)))
      have hle : ‖(2 : ℂ) - u‖ ≤ 7 / 4 := by rw [norm_sub_rev]; simpa [B, mem_closedBall, dist_eq_norm] using hm.1
      rw [hdiv_eq, divisor_eq_of_analyticOnNhd hf_an hf_nt hm.1, Int.cast_natCast]
      rw [divisor_eq_of_analyticOnNhd hf_an hf_nt hm.1] at hd
      exact ⟨hm.1, hpos, hle, by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natCast_ne_zero.mp hd)⟩
    have hsum_ge : L * (S32.card : ℝ) ≤ ∑ u ∈ S74, w u := calc
      L * (S32.card : ℝ) = ∑ _u ∈ S32, L := by simp [mul_comm]
      _ ≤ ∑ u ∈ S32, w u := Finset.sum_le_sum fun u hu => by
          obtain ⟨hu74, hu32⟩ := Finset.mem_filter.mp hu; obtain ⟨_, hpos, _, h1⟩ := hinfo u hu74
          have hle : ‖(2 : ℂ) - u‖ ≤ 3 / 2 := by rw [norm_sub_rev]; simpa [mem_closedBall, dist_eq_norm] using hu32
          have hlg : L ≤ Real.log ((7 / 4 : ℝ) * ‖(2 : ℂ) - u‖⁻¹) := by
            rw [← div_eq_mul_inv]; exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hR.le hpos hle)
          dsimp only [w]; nlinarith
      _ ≤ ∑ u ∈ S74, w u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ => by
          obtain ⟨_, hpos, hle, h1⟩ := hinfo u hu
          exact mul_nonneg (by linarith) (Real.log_nonneg (by rw [← div_eq_mul_inv, one_le_div hpos]; exact hle))
    exact ((le_div_iff₀' hL).mpr (hsum_ge.trans (hJ.symm.le.trans havg_le))).trans_eq (by ring)
  let Z : Finset ℝ := S32.image Complex.re
  have hZ_card : (Z.card : ℝ) ≤ (K_M / L) * Real.log (T + 2) :=
    (by exact_mod_cast Finset.card_image_le : (Z.card : ℝ) ≤ (S32.card : ℝ)).trans hS32_card
  have hLa' : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | z ≠ 1} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt) isOpen_ne
  have hpt : ∀ x : ℝ, (x : ℂ) + (T : ℂ) * I ≠ 1 := fun x h => by have := congrArg im h; simp at this; linarith
  have hcont_im : ContinuousOn (fun x : ℝ => (logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T : ℂ) * I)).im) (Icc (1 / 2) 2) :=
    continuous_im.comp_continuousOn ((hLa'.deriv.continuousOn.comp (by fun_prop) fun x _ => hpt x).div
      (hLa'.continuousOn.comp (by fun_prop) fun x _ => hpt x) hne)
  have hbd := backlund_interval_bound (by norm_num : (1 / 2 : ℝ) ≤ 2) hcont_im Z fun u v hu huv hv hnoZ =>
    backlund_subinterval_le χ hT hu huv hv hne fun x hx hre0 => by
      have hx_mem : x ∈ Icc (1 / 2 : ℝ) 2 := ⟨hu.trans hx.1.le, hx.2.le.trans hv⟩
      have hx32 : (x : ℂ) ∈ closedBall (2 : ℂ) (3 / 2) := by
        rw [mem_closedBall, dist_eq_norm, show (x : ℂ) - 2 = ((x - 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx_mem.1, hx_mem.2]
      have hx74 : (x : ℂ) ∈ S74 := (Set.Finite.mem_toFinset _).mpr ((divisor_ne_zero_iff_of_analyticOnNhd hf_an hf_nt).mpr
        ⟨closedBall_subset_closedBall (by norm_num) hx32, by rw [hf_real x, hre0, ofReal_zero]⟩)
      exact hnoZ x hx (Finset.mem_image.mpr ⟨(x : ℂ), Finset.mem_filter.mpr ⟨hx74, hx32⟩, by simp⟩)
  have hfil : ((Z.filter (fun x => x ∈ Ioo (1 / 2 : ℝ) 2)).card : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast Finset.card_filter_le Z _
  nlinarith [pi_pos]

lemma exists_zero_free_height {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ.IsPrimitive)
    {a : ℝ} (ha : 1 ≤ a) :
    ∃ T' ∈ Icc a (a + 1), ∀ z : ℂ, z.im = T' → DirichletCharacter.completedLFunction χ z ≠ 0 := by
  let B : Set ℝ := Complex.im '' nontrivialZeros (DirichletCharacter.LFunction χ) (a - 1 / 2) (a + 1)
  have hB_fin : B.Finite := (nontrivialZeros_LFunction_finite hχ (a - 1 / 2) (a + 1)).image Complex.im
  obtain ⟨T', hT'_mem, hT'_not⟩ := ((Ioo_infinite (by linarith : a < a + 1)).sdiff hB_fin).nonempty
  refine ⟨T', ⟨hT'_mem.1.le, hT'_mem.2.le⟩, fun z hzim h0 => ?_⟩
  have hz_im : 0 < z.im := by linarith [hT'_mem.1]
  have hr0 : 0 < z.re := by by_contra h; exact completedLFunction_ne_zero_of_re_le_zero hχ (not_lt.mp h) hz_im h0
  have hr1 : z.re < 1 := by by_contra h; exact completedLFunction_ne_zero_of_one_le_re χ (not_lt.mp h) (fun h1 => by rw [h1, one_im] at hz_im; linarith) h0
  rw [completedLFunction_eq_mul χ hr0 (fun h1 => by rw [h1, zero_im] at hz_im; linarith)] at h0
  have hL0 : DirichletCharacter.LFunction χ z = 0 := (mul_eq_zero.mp h0).resolve_left (gammaFactor_ne_zero χ hr0)
  exact hT'_not ⟨z, ⟨hL0, hr0, hr1, by linarith [hT'_mem.1], by linarith [hT'_mem.2]⟩, hzim⟩

/- Section 4: Digamma O(1) Asymptotic and Shifted Gammaℝ Integral -/

noncomputable def digamma (w : ℂ) : ℂ := logDeriv Complex.Gamma w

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
      rw [digamma, logDeriv_apply, hde, Gamma_ofReal, hdf, ofReal_div]
    rw [hdr, htr]; simp only [W, ofReal_add, ofReal_neg, ofReal_tsum]; congr 2; ext n; push_cast; ring
  exact ((hGa.deriv.div hGa hGne).eqOn_of_preconnected_of_frequently_eq hWa (convex_halfSpace_re_gt 0).isPreconnected (z₀ := (1 / 2 : ℂ)) (by simp [U]) (by
    rw [frequently_iff]; intro S hS; obtain ⟨V, hVo, hVm, hVs⟩ := mem_nhdsWithin.mp hS
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hVo (1 / 2 : ℂ) hVm
    let δ : ℝ := min (1 / 4) (ε / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
    refine ⟨((1 / 2 + δ : ℝ) : ℂ), hVs ⟨hb (by
      rw [mem_ball, dist_eq_norm, show ((1 / 2 + δ : ℝ) : ℂ) - (1 / 2 : ℂ) = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]; linarith [min_le_right (1 / 4 : ℝ) (ε / 2)]),
      fun h0 => by have := congrArg re h0; simp at this; linarith⟩,
      hreal (1 / 2 + δ) (by linarith) (by linarith [min_le_left (1 / 4 : ℝ) (ε / 2)])⟩)) hw

lemma harmonic_sub_log_le {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1)) - Real.log N| ≤ 1 := by
  have hlo : ∀ k : ℕ, Real.log ((k : ℝ) + 1) ≤ ∑ n ∈ Finset.range k, (1 : ℝ) / ((n : ℝ) + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have h1 := Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) by positivity)
      rw [Real.log_div (by positivity) (by positivity), show ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) by field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]; ring] at h1
      linarith
  have hhi : ∀ k : ℕ, ∑ n ∈ Finset.range (k + 1), (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 + Real.log ((k : ℝ) + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have h1 := Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1) / ((k : ℝ) + 1 + 1) by positivity)
      rw [Real.log_div (by positivity) (by positivity), show ((k : ℝ) + 1) / ((k : ℝ) + 1 + 1) - 1 = -(1 / ((k : ℝ) + 1 + 1)) by field_simp [show ((k : ℝ) + 1 + 1) ≠ 0 by positivity]; ring] at h1
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have h1 := hlo (m + 1); have h2 := hhi m
  have h3 : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) + 1) := Real.log_le_log (by positivity) (by linarith)
  rw [Nat.cast_add, Nat.cast_one] at h1 h3 ⊢; exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma norm_digamma_sub_log_le :
    ∃ C_ψ : ℝ, 0 < C_ψ ∧ ∀ w : ℂ, 0 < w.re → 1 ≤ ‖w‖ →
      ‖digamma w - (Real.log ‖w‖ : ℂ)‖ ≤ C_ψ := by
  refine ⟨|eulerMascheroniConstant| + 6, by positivity, fun w hw hwn => ?_⟩
  let N : ℕ := Nat.ceil ‖w‖
  have hN_ge : ‖w‖ ≤ (N : ℝ) := Nat.le_ceil ‖w‖
  have hN_pos : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith)
  have hN_lt : (N : ℝ) < ‖w‖ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN_posR : (0 : ℝ) < (N : ℝ) := by positivity
  let a : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) - 1 / (w + n)
  have htele : HasSum (fun k : ℕ => 1 / ((k : ℝ) + N) - 1 / ((k : ℝ) + N + 1)) (1 / (N : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun k => by linarith [one_div_le_one_div_of_le (show 0 < (k : ℝ) + N by positivity) (by linarith : (k : ℝ) + N ≤ (k : ℝ) + N + 1)]]
    have hps : ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 / ((k : ℝ) + N) - 1 / ((k : ℝ) + N + 1)) = 1 / (N : ℝ) - 1 / ((M : ℝ) + N) := fun M => by
      induction M with | zero => simp | succ M ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
    simp_rw [hps, one_div]
    simpa using tendsto_const_nhds.sub (show Tendsto (fun M : ℕ => ((M : ℝ) + N)⁻¹) atTop (𝓝 0) from
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have htail_bd : ∀ k : ℕ, ‖a (k + N)‖ ≤ (‖w‖ + 1) * (1 / ((k : ℝ) + N) - 1 / ((k : ℝ) + N + 1)) := fun k => by
    have hn1 : ((k + N : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + N)
    have hwn' : w + ((k + N : ℕ) : ℂ) ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) (k + N)]
    rw [show a (k + N) = (w - 1) / ((((k + N : ℕ) : ℂ) + 1) * (w + ((k + N : ℕ) : ℂ))) by dsimp [a]; field_simp [hn1, hwn']; ring,
      norm_div, norm_mul,
      show 1 / ((k : ℝ) + N) - 1 / ((k : ℝ) + N + 1) = 1 / (((k : ℝ) + N + 1) * ((k : ℝ) + N)) by
        field_simp [show (k : ℝ) + N ≠ 0 by positivity, show (k : ℝ) + N + 1 ≠ 0 by positivity]; ring, mul_one_div]
    have hd1 : ‖((k + N : ℕ) : ℂ) + 1‖ = (k : ℝ) + N + 1 := by
      rw [show ((k + N : ℕ) : ℂ) + 1 = ((((k : ℝ) + N + 1 : ℝ) : ℂ)) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hd2 : (k : ℝ) + N ≤ ‖w + ((k + N : ℕ) : ℂ)‖ := by have := re_le_norm (w + ((k + N : ℕ) : ℂ)); rw [Nat.cast_add]; simp at this; linarith
    exact div_le_div₀ (by positivity) (by simpa using norm_sub_le w 1) (by positivity) (by rw [hd1]; exact mul_le_mul_of_nonneg_left hd2 (by positivity))
  have hsn : Summable (fun k : ℕ => ‖a (k + N)‖) := (htele.summable.mul_left (‖w‖ + 1)).of_nonneg_of_le (fun _ => norm_nonneg _) htail_bd
  have hsum_a : Summable a := (summable_nat_add_iff N).mp hsn.of_norm
  have htail : ‖∑' k : ℕ, a (k + N)‖ ≤ 2 := by
    refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum htail_bd (htele.summable.mul_left (‖w‖ + 1))).trans ?_)
    rw [tsum_mul_left, htele.tsum_eq, mul_one_div, div_le_iff₀ hN_posR]; linarith
  let wS : ℂ := ∑ n ∈ Finset.range N, (1 : ℂ) / (w + (n : ℂ))
  let hS : ℂ := (∑ n ∈ Finset.range N, (1 : ℂ) / ((n : ℂ) + 1)) - (Real.log ‖w‖ : ℂ)
  have hwS : ‖wS‖ ≤ 2 := (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ => (1 : ℝ) / ‖w‖) fun n _ => by
    rw [norm_div, norm_one]
    have hnorm : ‖w‖ ≤ ‖w + (n : ℂ)‖ := by
      rw [Complex.norm_def, Complex.norm_def]; refine sqrt_le_sqrt ?_
      simp only [normSq_apply, add_re, natCast_re, add_im, natCast_im, add_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact one_div_le_one_div_of_le (by linarith) hnorm).trans (by simp [div_eq_mul_inv]; exact (div_le_iff₀ (by linarith)).mpr (by linarith))
  have hhS : ‖hS‖ ≤ 2 := by
    rw [show hS = (((∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1)) - Real.log ‖w‖ : ℝ) : ℂ) by dsimp [hS]; push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    have hld : |Real.log (N : ℝ) - Real.log ‖w‖| ≤ 1 := by
      rw [← Real.log_div hN_posR.ne' (by linarith), abs_of_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr hN_ge))]
      exact (Real.log_le_log (by positivity) ((div_le_iff₀ (by linarith)).mpr (by linarith : (N : ℝ) ≤ 2 * ‖w‖))).trans
        ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
    have htr := abs_add_le ((∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1)) - Real.log N) (Real.log N - Real.log ‖w‖)
    rw [sub_add_sub_cancel] at htr; linarith [harmonic_sub_log_le hN_pos]
  rw [digamma_weierstrass hw, ← hsum_a.sum_add_tsum_nat_add N,
    show -(eulerMascheroniConstant : ℂ) + ((∑ n ∈ Finset.range N, a n) + ∑' k : ℕ, a (k + N)) - (Real.log ‖w‖ : ℂ) =
      (-(eulerMascheroniConstant : ℂ) + hS) + (-wS) + ∑' k : ℕ, a (k + N) by simp only [a, hS, wS, Finset.sum_sub_distrib]; ring]
  have h1 := norm_add_le ((-(eulerMascheroniConstant : ℂ) + hS) + (-wS)) (∑' k : ℕ, a (k + N))
  have h2 := norm_add_le (-(eulerMascheroniConstant : ℂ) + hS) (-wS)
  have h3 := norm_add_le (-(eulerMascheroniConstant : ℂ)) hS
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at h3; rw [norm_neg] at h2; linarith

lemma logDeriv_Gammaℝ_eq {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = (1 / 2 : ℂ) * (-(Real.log π : ℂ) + digamma (s / 2)) := by
  have h1_ne : (π : ℂ) ^ (-s / 2) ≠ 0 := by rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_ne_zero)]; exact Complex.exp_ne_zero _
  have h2_ne : Complex.Gamma (s / 2) ≠ 0 := Gamma_ne_zero fun m h => by have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd1 : HasDerivAt (fun w : ℂ => (π : ℂ) ^ (-w / 2)) ((π : ℂ) ^ (-s / 2) * (Real.log π : ℂ) * (-1 / 2)) s := by
    have hcp := (by simpa using (hasDerivAt_id s).neg.div_const 2 : HasDerivAt (fun w : ℂ => -w / 2) (-1 / 2) s).const_cpow
      (c := (π : ℂ)) (Or.inl (ofReal_ne_zero.mpr pi_ne_zero))
    rwa [← ofReal_log pi_pos.le] at hcp
  have hd2 : HasDerivAt (fun w : ℂ => Complex.Gamma (w / 2)) (deriv Complex.Gamma (s / 2) * (1 / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) fun m h => by have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt.comp s
      (by simpa using (hasDerivAt_id s).div_const 2)
  rw [show Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) from funext Gammaℝ_def,
    logDeriv_mul s h1_ne h2_ne hd1.differentiableAt hd2.differentiableAt, logDeriv_apply, logDeriv_apply, hd1.deriv, hd2.deriv, digamma, logDeriv_apply]
  field_simp [h1_ne, h2_ne]

lemma norm_logDeriv_Gammaℝ_sub_le :
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ s : ℂ, 0 < s.re → 2 ≤ ‖s‖ →
      ‖logDeriv Gammaℝ s - (1 / 2 : ℂ) * (Real.log (‖s‖ / 2) : ℂ)‖ ≤ C_G := by
  obtain ⟨C_ψ, hC_ψ, hψ⟩ := norm_digamma_sub_log_le
  refine ⟨(C_ψ + |Real.log π|) / 2, by positivity, fun s hs hsn => ?_⟩
  rw [logDeriv_Gammaℝ_eq hs,
    show (1 / 2 : ℂ) * (-(Real.log π : ℂ) + digamma (s / 2)) - (1 / 2 : ℂ) * (Real.log (‖s‖ / 2) : ℂ) =
      (1 / 2 : ℂ) * (-(Real.log π : ℂ) + (digamma (s / 2) - (Real.log ‖s / 2‖ : ℂ))) by rw [norm_div, Complex.norm_ofNat]; ring,
    norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
  have h1 := hψ (s / 2) (by simp; linarith) (by rw [norm_div, Complex.norm_ofNat]; linarith)
  have h2 := norm_add_le (-(Real.log π : ℂ)) (digamma (s / 2) - (Real.log ‖s / 2‖ : ℂ))
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at h2; linarith

lemma norm_logDeriv_Gammaℝ_top_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ C_Gt : ℝ, 0 < C_Gt ∧ ∀ T : ℝ, 5 ≤ T → ∀ x ∈ Icc (1 / 2 : ℝ) 2,
      ‖logDeriv Gammaℝ ((x : ℂ) + (T : ℂ) * I + (a : ℂ))‖ ≤ C_Gt * Real.log (T + 2) := by
  obtain ⟨C_G, hC_G, hG⟩ := norm_logDeriv_Gammaℝ_sub_le
  refine ⟨C_G + 1, by positivity, fun T hT x hx => ?_⟩
  let s : ℂ := (x : ℂ) + (T : ℂ) * I + (a : ℂ)
  have hsn : 2 ≤ ‖s‖ := by have := abs_im_le_norm s; simp [s] at this; rw [abs_of_pos (by linarith)] at this; linarith
  have hsub := hG s (by simp [s]; linarith [hx.1]) hsn
  have hle : ‖s‖ / 2 ≤ T + 2 := by
    have := norm_le_abs_re_add_abs_im s; simp [s] at this
    rw [abs_of_pos (by linarith [hx.1]), abs_of_pos (by linarith)] at this; linarith [hx.2]
  have hlog_nn : 0 ≤ Real.log (‖s‖ / 2) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (‖s‖ / 2) ≤ Real.log (T + 2) := Real.log_le_log (by linarith) hle
  have h1 : 1 ≤ Real.log (T + 2) := by have := exp_one_lt_d9; rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have htri := norm_add_le (logDeriv Gammaℝ s - (1 / 2 : ℂ) * (Real.log (‖s‖ / 2) : ℂ)) ((1 / 2 : ℂ) * (Real.log (‖s‖ / 2) : ℂ))
  rw [sub_add_cancel, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn] at htri
  nlinarith

lemma continuous_logDeriv_Gammaℝ_vert {a : ℝ} (ha0 : 0 ≤ a) :
    Continuous (fun y : ℝ => logDeriv Gammaℝ ((2 : ℂ) + (y : ℂ) * I + (a : ℂ))) := by
  have hGa : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := DifferentiableOn.analyticOnNhd (fun z hz =>
    (Complex.differentiableAt_Gamma z fun m h => by have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt)
    (isOpen_lt continuous_const continuous_re)
  have hdc : ContinuousOn digamma {z : ℂ | 0 < z.re} := (hGa.deriv.div hGa fun z hz => Gamma_ne_zero fun m h => by
    have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).continuousOn
  rw [show (fun y : ℝ => logDeriv Gammaℝ ((2 : ℂ) + (y : ℂ) * I + (a : ℂ))) =
    fun y : ℝ => (1 / 2 : ℂ) * (-(Real.log π : ℂ) + digamma (((2 : ℂ) + (y : ℂ) * I + (a : ℂ)) / 2)) from
    funext fun _ => logDeriv_Gammaℝ_eq (by simp; linarith)]
  exact continuous_const.mul (continuous_const.add (hdc.comp_continuous (by fun_prop) fun _ => by simp; linarith))

lemma integral_re_logDeriv_Gammaℝ_shift {a t₀ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (ht0 : 1 ≤ t₀) (ht0' : t₀ ≤ 2) :
    ∃ C_Gi : ℝ, 0 < C_Gi ∧ ∀ T : ℝ, 5 ≤ T →
      |(∫ y in t₀..T, (logDeriv Gammaℝ ((2 : ℂ) + (y : ℂ) * I + (a : ℂ))).re) - (1 / 2) * T * Real.log T| ≤ C_Gi * T := by
  obtain ⟨C_G, hC_G, hG⟩ := norm_logDeriv_Gammaℝ_sub_le
  refine ⟨C_G + 4, by positivity, fun T hT => ?_⟩
  let z (y : ℝ) : ℂ := (2 : ℂ) + (y : ℂ) * I + (a : ℂ)
  let g (y : ℝ) : ℝ := (logDeriv Gammaℝ (z y)).re
  have hg_cont : Continuous g := continuous_re.comp (continuous_logDeriv_Gammaℝ_vert ha0)
  have hge2 : ∀ y : ℝ, 2 ≤ ‖z y‖ := fun y => by have := re_le_norm (z y); simp [z] at this; linarith
  have hgG : ∀ y : ℝ, |g y - 1 / 2 * Real.log (‖z y‖ / 2)| ≤ C_G := fun y => by
    have h1 := (abs_re_le_norm _).trans (hG (z y) (by simp [z]; linarith) (hge2 y))
    simp only [sub_re, mul_re, one_div, ofReal_re, ofReal_im, mul_zero, sub_zero] at h1
    rwa [show ((2 : ℂ)⁻¹).re = 1 / 2 by simp] at h1
  have hci : IntervalIntegrable (fun y : ℝ => (1 / 2 : ℝ) * Real.log y) volume t₀ T :=
    (continuousOn_const.mul (continuousOn_log.mono fun y hy => by rw [uIcc_of_le (by linarith)] at hy; exact ne_of_gt (by linarith [hy.1]))).intervalIntegrable
  have hlog_int : ∫ y in t₀..T, (1 / 2 : ℝ) * Real.log y = (1 / 2) * (T * Real.log T - T) - (1 / 2) * (t₀ * Real.log t₀ - t₀) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => (1 / 2 : ℝ) * (x * Real.log x - x)) (fun y hy => by
      rw [uIcc_of_le (by linarith)] at hy; have hy0 : y ≠ 0 := by linarith [hy.1]
      simpa [mul_inv_cancel₀ hy0] using (((hasDerivAt_id y).mul (Real.hasDerivAt_log hy0)).sub (hasDerivAt_id y)).const_mul (1 / 2 : ℝ)) hci]
  have hdiff_int : |(∫ y in t₀..T, g y) - ((1 / 2) * (T * Real.log T - T) - (1 / 2) * (t₀ * Real.log t₀ - t₀))| ≤ (C_G + 1) * (T - t₀) := by
    rw [← hlog_int, ← intervalIntegral.integral_sub (hg_cont.intervalIntegrable t₀ T) hci]
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans <|
      (intervalIntegral.integral_mono_on (g := fun _ => C_G + 1) (by linarith) ((hg_cont.intervalIntegrable t₀ T).sub hci).abs intervalIntegrable_const fun y hy => ?_).trans_eq (by simp; ring)
    have hy1 : 1 ≤ y := ht0.trans hy.1
    have hlo : y / 2 ≤ ‖z y‖ / 2 := by have := abs_im_le_norm (z y); simp [z] at this; rw [abs_of_pos (by linarith)] at this; linarith
    have hhi : ‖z y‖ / 2 ≤ 2 * y := by have := norm_le_abs_re_add_abs_im (z y); simp [z] at this; rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at this; linarith
    have hld : |Real.log (‖z y‖ / 2) - Real.log y| ≤ 1 := by
      rw [← Real.log_div (by linarith [hge2 y]) (by linarith), abs_le]
      have hd1 : 1 / 2 ≤ (‖z y‖ / 2) / y := (le_div_iff₀ (by linarith)).mpr (by linarith)
      have hd2 : (‖z y‖ / 2) / y ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      have hl2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      refine ⟨?_, (Real.log_le_log (by linarith) hd2).trans hl2⟩
      have : -Real.log 2 = Real.log (1 / 2) := by rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
      linarith [Real.log_le_log (by norm_num) hd1]
    have htr := abs_add_le (g y - 1 / 2 * Real.log (‖z y‖ / 2)) (1 / 2 * (Real.log (‖z y‖ / 2) - Real.log y))
    rw [show (g y - 1 / 2 * Real.log (‖z y‖ / 2)) + 1 / 2 * (Real.log (‖z y‖ / 2) - Real.log y) = g y - 1 / 2 * Real.log y by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htr
    linarith [hgG y]
  have hlogt0 : 0 ≤ Real.log t₀ ∧ Real.log t₀ ≤ 1 :=
    ⟨Real.log_nonneg ht0, (Real.log_le_log (by linarith) ht0').trans ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))⟩
  have hrem : |-(1 / 2) * T - (1 / 2) * (t₀ * Real.log t₀ - t₀)| ≤ 2 * T := by
    rw [abs_le]; constructor <;> nlinarith
  have htr := abs_add_le ((∫ y in t₀..T, g y) - ((1 / 2) * (T * Real.log T - T) - (1 / 2) * (t₀ * Real.log t₀ - t₀)))
    (-(1 / 2) * T - (1 / 2) * (t₀ * Real.log t₀ - t₀))
  rw [show ((∫ y in t₀..T, g y) - ((1 / 2) * (T * Real.log T - T) - (1 / 2) * (t₀ * Real.log t₀ - t₀))) +
    (-(1 / 2) * T - (1 / 2) * (t₀ * Real.log t₀ - t₀)) = (∫ y in t₀..T, g y) - (1 / 2) * T * Real.log T by ring] at htr
  nlinarith

/- Section 5: Upper Rectangle Contour Integral, Argument Principle, and RvM O(T) -/

noncomputable def rectInt (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  ((∫ x in x₁..x₂, f ((x : ℂ) + (y₁ : ℂ) * I)) - (∫ x in x₁..x₂, f ((x : ℂ) + (y₂ : ℂ) * I))) +
    I * ((∫ y in y₁..y₂, f ((x₂ : ℂ) + (y : ℂ) * I)) - (∫ y in y₁..y₂, f ((x₁ : ℂ) + (y : ℂ) * I)))

def rectEdge (x₁ x₂ y₁ y₂ : ℝ) : Set ℂ :=
  {z : ℂ | (z.re ∈ uIcc x₁ x₂ ∧ (z.im = y₁ ∨ z.im = y₂)) ∨ ((z.re = x₁ ∨ z.re = x₂) ∧ z.im ∈ uIcc y₁ y₂)}

lemma rectInt_eq_zero_of_differentiableOn {f : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : DifferentiableOn ℂ f (uIcc x₁ x₂ ×ℂ uIcc y₁ y₂)) : rectInt f x₁ x₂ y₁ y₂ = 0 := by
  have h0 := integral_boundary_rect_eq_zero_of_differentiableOn f ((x₁ : ℂ) + (y₁ : ℂ) * I) ((x₂ : ℂ) + (y₂ : ℂ) * I)
    (by simpa [reProdIm] using hf)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
    add_im, mul_im, zero_add, smul_eq_mul] at h0
  rw [rectInt, mul_sub]; linear_combination h0

lemma rectInt_congr {f g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ} (hfg : EqOn f g (rectEdge x₁ x₂ y₁ y₂)) :
    rectInt f x₁ x₂ y₁ y₂ = rectInt g x₁ x₂ y₁ y₂ := by
  unfold rectInt
  have h1 : ∀ y : ℝ, (y = y₁ ∨ y = y₂) → ∫ x in x₁..x₂, f ((x : ℂ) + (y : ℂ) * I) = ∫ x in x₁..x₂, g ((x : ℂ) + (y : ℂ) * I) :=
    fun y hy => intervalIntegral.integral_congr fun x hx => hfg (Or.inl ⟨by simpa using hx, by simpa using hy⟩)
  have h2 : ∀ x : ℝ, (x = x₁ ∨ x = x₂) → ∫ y in y₁..y₂, f ((x : ℂ) + (y : ℂ) * I) = ∫ y in y₁..y₂, g ((x : ℂ) + (y : ℂ) * I) :=
    fun x hx => intervalIntegral.integral_congr fun y hy => hfg (Or.inr ⟨by simpa using hx, by simpa using hy⟩)
  rw [h1 y₁ (Or.inl rfl), h1 y₂ (Or.inr rfl), h2 x₂ (Or.inr rfl), h2 x₁ (Or.inl rfl)]

lemma rectInt_add {f g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : ContinuousOn f (rectEdge x₁ x₂ y₁ y₂)) (hg : ContinuousOn g (rectEdge x₁ x₂ y₁ y₂)) :
    rectInt (fun z => f z + g z) x₁ x₂ y₁ y₂ = rectInt f x₁ x₂ y₁ y₂ + rectInt g x₁ x₂ y₁ y₂ := by
  have hix : ∀ (h : ℂ → ℂ), ContinuousOn h (rectEdge x₁ x₂ y₁ y₂) → ∀ y : ℝ, (y = y₁ ∨ y = y₂) →
      IntervalIntegrable (fun x : ℝ => h ((x : ℂ) + (y : ℂ) * I)) volume x₁ x₂ := fun h hh y hy =>
    (hh.comp (by fun_prop) fun x hx => Or.inl ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  have hiy : ∀ (h : ℂ → ℂ), ContinuousOn h (rectEdge x₁ x₂ y₁ y₂) → ∀ x : ℝ, (x = x₁ ∨ x = x₂) →
      IntervalIntegrable (fun y : ℝ => h ((x : ℂ) + (y : ℂ) * I)) volume y₁ y₂ := fun h hh x hx =>
    (hh.comp (by fun_prop) fun y hy => Or.inr ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  unfold rectInt
  rw [intervalIntegral.integral_add (hix f hf y₁ (Or.inl rfl)) (hix g hg y₁ (Or.inl rfl)),
    intervalIntegral.integral_add (hix f hf y₂ (Or.inr rfl)) (hix g hg y₂ (Or.inr rfl)),
    intervalIntegral.integral_add (hiy f hf x₂ (Or.inr rfl)) (hiy g hg x₂ (Or.inr rfl)),
    intervalIntegral.integral_add (hiy f hf x₁ (Or.inl rfl)) (hiy g hg x₁ (Or.inl rfl))]; ring

lemma rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) :
    rectInt (fun z => c * f z) x₁ x₂ y₁ y₂ = c * rectInt f x₁ x₂ y₁ y₂ := by
  unfold rectInt; simp only [intervalIntegral.integral_const_mul]; ring

lemma continuousOn_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {E : Set ℂ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) E) : ContinuousOn (fun z => ∑ i ∈ s, f i z) E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    have heq : (fun z => ∑ i ∈ insert a t, f i z) = fun z => f a z + ∑ i ∈ t, f i z := funext fun z => Finset.sum_insert ha
    rw [heq]; exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma rectInt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (rectEdge x₁ x₂ y₁ y₂)) :
    rectInt (fun z => ∑ i ∈ s, f i z) x₁ x₂ y₁ y₂ = ∑ i ∈ s, rectInt (f i) x₁ x₂ y₁ y₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rectInt]
  | insert a t ha ih =>
    have heq : (fun z => ∑ i ∈ insert a t, f i z) = fun z => f a z + ∑ i ∈ t, f i z := funext fun z => Finset.sum_insert ha
    have hct : ContinuousOn (fun z => ∑ i ∈ t, f i z) (rectEdge x₁ x₂ y₁ y₂) :=
      continuousOn_finsetSum t fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [heq, rectInt_add (hf a (Finset.mem_insert_self a t)) hct, ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

lemma log_sub_log_rot {w : ℂ} (hre : 0 < w.re) (him : w.im < 0) :
    Complex.log (w * I) - Complex.log w = (π / 2 : ℂ) * I := by
  rw [Complex.log, Complex.log]
  have hnorm : ‖w * I‖ = ‖w‖ := by rw [norm_mul, norm_I, mul_one]
  have harg_lt0 : w.arg < 0 := arg_neg_iff.mpr him
  have harg_gt : -(π / 2) < w.arg := (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).1
  have harg_mul : (w * I).arg = w.arg + π / 2 := by
    have hw_ne : w ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
    have hprod : w * I = (‖w * I‖ : ℂ) * cexp (((w.arg + π / 2 : ℝ) : ℂ) * I) := by
      rw [hnorm, show (((w.arg + π / 2 : ℝ) : ℂ) * I) = (w.arg : ℂ) * I + (π / 2 : ℂ) * I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← mul_assoc, norm_mul_exp_arg_mul_I]
    have h2 := arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr (mul_ne_zero hw_ne I_ne_zero))
      (show w.arg + π / 2 ∈ Ioc (-π) π from ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
    rw [← Complex.exp_mul_I, ← hprod] at h2; exact h2
  rw [hnorm, harg_mul]; push_cast; ring

lemma rectInt_inv_sub {a : ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ < a.re) (hx₂ : a.re < x₂) (hy₁ : y₁ < a.im) (hy₂ : a.im < y₂) :
    rectInt (fun s => (s - a)⁻¹) x₁ x₂ y₁ y₂ = 2 * π * I := by
  have hftc : ∀ (c d z₀ : ℂ) (t₁ t₂ : ℝ), (∀ t ∈ uIcc t₁ t₂, 0 < (c * (z₀ + d * (t : ℂ) - a)).re) →
      d * ∫ t in t₁..t₂, (z₀ + d * (t : ℂ) - a)⁻¹ =
        Complex.log (c * (z₀ + d * (t₂ : ℂ) - a)) - Complex.log (c * (z₀ + d * (t₁ : ℂ) - a)) := fun c d z₀ t₁ t₂ hpos => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Complex.log (c * (z₀ + d * (t : ℂ) - a))) (fun t ht => ?_)
      (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t ht h0 => by
        have := hpos t ht; rw [h0, mul_zero, zero_re] at this; exact lt_irrefl 0 this)).intervalIntegrable
    have h1 : HasDerivAt (fun s : ℝ => c * (z₀ + d * (s : ℂ) - a)) (c * d) t := by
      simpa using ((((ofRealCLM.hasDerivAt (x := t)).const_mul d).const_add z₀).sub_const a).const_mul c
    have h2 := ((hasDerivAt_log (Or.inl (hpos t ht))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1
    change HasDerivAt _ ((c * d) * (c * (z₀ + d * (t : ℂ) - a))⁻¹) t at h2
    have hc0 : c ≠ 0 := fun h0 => by have := hpos t ht; simp [h0] at this
    rwa [mul_inv, mul_comm c d, mul_assoc, ← mul_assoc c, mul_inv_cancel₀ hc0, one_mul] at h2
  have hx : ∀ (c : ℂ) (y : ℝ), (∀ x ∈ uIcc x₁ x₂, 0 < (c * ((x : ℂ) + (y : ℂ) * I - a)).re) →
      ∫ x in x₁..x₂, ((x : ℂ) + (y : ℂ) * I - a)⁻¹ = Complex.log (c * ((x₂ : ℂ) + (y : ℂ) * I - a)) - Complex.log (c * ((x₁ : ℂ) + (y : ℂ) * I - a)) :=
    fun c y h => by simpa [add_comm] using hftc c 1 ((y : ℂ) * I) x₁ x₂ (by simpa [add_comm] using h)
  have hy : ∀ (c : ℂ) (x : ℝ), (∀ y ∈ uIcc y₁ y₂, 0 < (c * ((x : ℂ) + (y : ℂ) * I - a)).re) →
      I * ∫ y in y₁..y₂, ((x : ℂ) + (y : ℂ) * I - a)⁻¹ = Complex.log (c * ((x : ℂ) + (y₂ : ℂ) * I - a)) - Complex.log (c * ((x : ℂ) + (y₁ : ℂ) * I - a)) :=
    fun c x h => by simpa [mul_comm I] using hftc c I (x : ℂ) y₁ y₂ (by simpa [mul_comm I] using h)
  unfold rectInt
  rw [mul_sub, hx I y₁ (fun _ _ => by simp; linarith), hx (-I) y₂ (fun _ _ => by simp; linarith),
    hy 1 x₂ (fun _ _ => by simp; linarith), hy (-1) x₁ (fun _ _ => by simp; linarith)]
  have h1 := log_sub_log_rot (w := -I * ((x₂ : ℂ) + (y₂ : ℂ) * I - a)) (by simp; linarith) (by simp; linarith)
  have h2 := log_sub_log_rot (w := -1 * ((x₁ : ℂ) + (y₂ : ℂ) * I - a)) (by simp; linarith) (by simp; linarith)
  have h3 := log_sub_log_rot (w := I * ((x₁ : ℂ) + (y₁ : ℂ) * I - a)) (by simp; linarith) (by simp; linarith)
  have h4 := log_sub_log_rot (w := 1 * ((x₂ : ℂ) + (y₁ : ℂ) * I - a)) (by simp; linarith) (by simp; linarith)
  rw [show -I * ((x₂ : ℂ) + (y₂ : ℂ) * I - a) * I = 1 * ((x₂ : ℂ) + (y₂ : ℂ) * I - a) by ring_nf; simp [I_sq]; ring] at h1
  rw [show -1 * ((x₁ : ℂ) + (y₂ : ℂ) * I - a) * I = -I * ((x₁ : ℂ) + (y₂ : ℂ) * I - a) by ring] at h2
  rw [show I * ((x₁ : ℂ) + (y₁ : ℂ) * I - a) * I = -1 * ((x₁ : ℂ) + (y₁ : ℂ) * I - a) by ring_nf; simp [I_sq]; ring] at h3
  rw [show 1 * ((x₂ : ℂ) + (y₁ : ℂ) * I - a) * I = I * ((x₂ : ℂ) + (y₁ : ℂ) * I - a) by ring] at h4
  linear_combination h1 + h2 + h3 + h4

lemma logDeriv_completedLFunction_eq {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    {s : ℂ} (hre : 0 < s.re) (him : 0 < s.im) (hL : DirichletCharacter.LFunction χ s ≠ 0) :
    logDeriv (DirichletCharacter.completedLFunction χ) s =
      logDeriv Gammaℝ (s + (aχ χ : ℂ)) + logDeriv (DirichletCharacter.LFunction χ) s := by
  have hev : DirichletCharacter.completedLFunction χ =ᶠ[𝓝 s]
      fun w => DirichletCharacter.gammaFactor χ w * DirichletCharacter.LFunction χ w := by
    filter_upwards [((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)).mem_nhds ⟨hre, him⟩] with w hw
    have hw2 : 0 < w.im := hw.2
    exact completedLFunction_eq_mul χ hw.1 (fun h => by rw [h, zero_im] at hw2; linarith)
  have h1 : s ≠ 1 := fun h => by rw [h, one_im] at him; linarith
  have hld : logDeriv (DirichletCharacter.completedLFunction χ) s =
      logDeriv (fun w => DirichletCharacter.gammaFactor χ w * DirichletCharacter.LFunction χ w) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [hld, logDeriv_mul (f := DirichletCharacter.gammaFactor χ) (g := DirichletCharacter.LFunction χ) s
    (gammaFactor_ne_zero χ hre) hL ((gammaFactor_analyticOn χ s hre).differentiableAt)
    (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl h1))]
  congr 1
  rw [show DirichletCharacter.gammaFactor χ = fun w => Gammaℝ (w + (aχ χ : ℂ)) from funext (gammaFactor_eq χ),
    logDeriv_apply, logDeriv_apply, deriv_comp_add_const]

lemma rectInt_logDeriv_completedLFunction {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (hχ : χ.IsPrimitive) {t₀ T : ℝ} (ht0 : 1 ≤ t₀) (htT : t₀ < T)
    (hno0 : ∀ z : ℂ, z.im = t₀ → DirichletCharacter.completedLFunction χ z ≠ 0)
    (hnoT : ∀ z : ℂ, z.im = T → DirichletCharacter.completedLFunction χ z ≠ 0) :
    rectInt (logDeriv (DirichletCharacter.completedLFunction χ)) (-1) 2 t₀ T =
      2 * π * I * (N (DirichletCharacter.LFunction χ) t₀ T : ℂ) := by
  classical
  let Λ := DirichletCharacter.completedLFunction χ
  let U : Set ℂ := {z : ℂ | -2 < z.re ∧ z.re < 3 ∧ t₀ - 1 / 2 < z.im ∧ z.im < T + 1}
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
  let K : Set ℂ := Icc (-2 : ℝ) 3 ×ℂ Icc (t₀ - 1 / 2) (T + 1)
  have hUK : U ⊆ K := fun _ h => ⟨⟨h.1.le, h.2.1.le⟩, ⟨h.2.2.1.le, h.2.2.2.le⟩⟩
  have hKH : K ⊆ {z : ℂ | 0 < z.im} := fun z hz => by show 0 < z.im; linarith [hz.2.1]
  have hΛa : AnalyticOnNhd ℂ Λ K := (completedLFunction_analyticOn_uhp χ).mono hKH
  have hntK : ∀ u ∈ K, analyticOrderAt Λ u ≠ ⊤ := fun u hu => analyticOrderAt_completedLFunction_ne_top χ (hKH hu)
  have hdi : ∀ {u}, MeromorphicOn.divisor Λ U u ≠ 0 ↔ u ∈ U ∧ Λ u = 0 :=
    divisor_ne_zero_iff_of_analyticOnNhd (hΛa.mono hUK) (fun u hu => hntK u (hUK hu))
  have hfinU : (MeromorphicOn.divisor Λ U).support.Finite :=
    ((MeromorphicOn.divisor Λ K).finiteSupport (isCompact_Icc.reProdIm isCompact_Icc)).subset fun _ hz =>
      (divisor_ne_zero_iff_of_analyticOnNhd hΛa hntK).mpr ⟨hUK (hdi.mp hz).1, (hdi.mp hz).2⟩
  obtain ⟨g, hg_an, hg_ne, hfac⟩ := extract_zeros_on_open hUo (hΛa.mono hUK) (fun u hu => hntK u (hUK hu)) hfinU
  let S := hfinU.toFinset
  let S_in := S.filter (fun ρ => t₀ < ρ.im ∧ ρ.im < T)
  let S_out := S.filter (fun ρ => ¬ (t₀ < ρ.im ∧ ρ.im < T))
  let E := rectEdge (-1) 2 t₀ T
  let Rbox : Set ℂ := uIcc (-1 : ℝ) 2 ×ℂ uIcc t₀ T
  let m := analyticOrderNatAt Λ
  have hS0 : ∀ ρ ∈ S, ρ ∈ U ∧ Λ ρ = 0 := fun _ h => hdi.mp (hfinU.mem_toFinset.mp h)
  have hRU : Rbox ⊆ U := fun z hz => by
    have hx : z.re ∈ Icc (-1 : ℝ) 2 := by simpa [Rbox, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 2)] using hz.1
    have hy : z.im ∈ Icc t₀ T := by simpa [Rbox, uIcc_of_le htT.le] using hz.2
    exact ⟨by linarith [hx.1], by linarith [hx.2], by linarith [hy.1], by linarith [hy.2]⟩
  have hER : E ⊆ Rbox := fun z hz => by
    rcases hz with ⟨hx, h | h⟩ | ⟨h | h, hy⟩
    · exact ⟨hx, by simp only [mem_preimage, h]; exact left_mem_uIcc⟩
    · exact ⟨hx, by simp only [mem_preimage, h]; exact right_mem_uIcc⟩
    · exact ⟨by simp only [mem_preimage, h]; exact left_mem_uIcc, hy⟩
    · exact ⟨by simp only [mem_preimage, h]; exact right_mem_uIcc, hy⟩
  have hEn : ∀ z ∈ E, Λ z ≠ 0 := fun z hz => by
    have hzim : 0 < z.im := hKH (hUK (hRU (hER hz)))
    rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩
    · exact hno0 z h
    · exact hnoT z h
    · exact completedLFunction_ne_zero_of_re_le_zero hχ (by linarith) hzim
    · exact completedLFunction_ne_zero_of_one_le_re χ (by linarith) (fun h1 => by rw [h1, one_im] at hzim; linarith)
  let h_holo : ℂ → ℂ := fun z => logDeriv g z + ∑ ρ ∈ S_out, (m ρ : ℂ) * (z - ρ)⁻¹
  have hhd : DifferentiableOn ℂ h_holo Rbox :=
    DifferentiableOn.add (fun z hz => ((hg_an.deriv z (hRU hz)).differentiableAt.div (hg_an z (hRU hz)).differentiableAt (hg_ne z (hRU hz))).differentiableWithinAt)
      (DifferentiableOn.fun_sum fun ρ hρ => (differentiableOn_const _).mul ((differentiableOn_id.sub_const ρ).inv fun z hz h0 => by
        have hρ0 := (hS0 ρ (Finset.mem_filter.mp hρ).1).2
        have hnot := (Finset.mem_filter.mp hρ).2
        have hy : z.im ∈ Icc t₀ T := by simpa [Rbox, uIcc_of_le htT.le] using hz.2
        have hzr : z = ρ := sub_eq_zero.mp h0; rw [hzr] at hy
        rcases hy.1.eq_or_lt with h1 | h1
        · exact hno0 ρ h1.symm hρ0
        · rcases hy.2.eq_or_lt with h2 | h2
          · exact hnoT ρ h2 hρ0
          · exact hnot ⟨h1, h2⟩))
  have hcongr : EqOn (logDeriv Λ) (fun z => h_holo z + ∑ ρ ∈ S_in, (m ρ : ℂ) * (z - ρ)⁻¹) E := fun z hz => by
    have hzU := hRU (hER hz)
    have hzr : ∀ ρ ∈ S, z - ρ ≠ 0 := fun ρ hρ h0 => hEn z hz (sub_eq_zero.mp h0 ▸ (hS0 ρ hρ).2)
    have hev : Λ =ᶠ[𝓝 z] fun w => (∏ ρ ∈ S, (w - ρ) ^ m ρ) * g w := by filter_upwards [hUo.mem_nhds hzU] with w hw; exact hfac w hw
    have hld1 : logDeriv Λ z = logDeriv (fun w => (∏ ρ ∈ S, (w - ρ) ^ m ρ) * g w) z := by rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    have hldP : logDeriv (fun w => ∏ ρ ∈ S, (w - ρ) ^ m ρ) z = ∑ ρ ∈ S, (m ρ : ℂ) * (z - ρ)⁻¹ := by
      rw [show logDeriv (fun w => ∏ ρ ∈ S, (w - ρ) ^ m ρ) z = ∑ ρ ∈ S, logDeriv (fun w => (w - ρ) ^ m ρ) z from
        logDeriv_finset_prod S (fun ρ _ => (differentiableAt_id.sub_const ρ).pow _) (fun ρ hρ => pow_ne_zero _ (hzr ρ hρ))]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hd : HasDerivAt (fun w : ℂ => (w - ρ) ^ m ρ) ((m ρ : ℂ) * (z - ρ) ^ (m ρ - 1)) z := by
        simpa using ((hasDerivAt_id z).sub_const ρ).fun_pow (m ρ)
      rw [logDeriv_apply, hd.deriv]; cases hm : m ρ with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one, pow_succ]; field_simp [hzr ρ hρ, pow_ne_zero k (hzr ρ hρ)]
    have hPd : DifferentiableAt ℂ (fun w => ∏ ρ ∈ S, (w - ρ) ^ m ρ) z :=
      DifferentiableAt.fun_finsetProd fun ρ _ => (differentiableAt_id.sub_const ρ).pow _
    rw [hld1, logDeriv_mul z (Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hzr ρ hρ)) (hg_ne z hzU)
      hPd (hg_an z hzU).differentiableAt, hldP, ← Finset.sum_filter_add_sum_filter_not S (fun ρ => t₀ < ρ.im ∧ ρ.im < T)]
    dsimp only [h_holo, S_in, S_out]; ring
  have hSc : ∀ ρ ∈ S_in, ContinuousOn (fun z : ℂ => (m ρ : ℂ) * (z - ρ)⁻¹) E := fun ρ hρ =>
    continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun z hz h0 =>
      hEn z hz (sub_eq_zero.mp h0 ▸ (hS0 ρ (Finset.mem_filter.mp hρ).1).2))
  have hrect : rectInt (logDeriv Λ) (-1) 2 t₀ T = 2 * π * I * ((∑ ρ ∈ S_in, m ρ : ℕ) : ℂ) := by
    rw [rectInt_congr hcongr, rectInt_add (hhd.continuousOn.mono hER) (continuousOn_finsetSum S_in hSc),
      rectInt_eq_zero_of_differentiableOn hhd, zero_add, rectInt_finset_sum S_in hSc,
      Finset.sum_congr rfl fun ρ hρ => show rectInt (fun z => (m ρ : ℂ) * (z - ρ)⁻¹) (-1) 2 t₀ T = 2 * π * I * (m ρ : ℂ) from by
        have hρ0 := (hS0 ρ (Finset.mem_filter.mp hρ).1).2
        have hρim := (Finset.mem_filter.mp hρ).2
        have hpos : 0 < ρ.im := by linarith [hρim.1]
        have hr0 : 0 < ρ.re := by by_contra h; exact completedLFunction_ne_zero_of_re_le_zero hχ (not_lt.mp h) hpos hρ0
        have hr1 : ρ.re < 1 := by by_contra h; exact completedLFunction_ne_zero_of_one_le_re χ (not_lt.mp h) (fun h1 => by rw [h1, one_im] at hpos; linarith) hρ0
        rw [rectInt_const_mul, rectInt_inv_sub (by linarith) (by linarith) hρim.1 hρim.2]; ring,
      ← Finset.mul_sum, Nat.cast_sum]
  rw [hrect]; congr 1; norm_cast
  unfold N Complex.zeroCountOn
  have hS_in_iff : ∀ ρ : ℂ, ρ ∈ S_in ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ t₀ < ρ.im ∧ ρ.im < T ∧ DirichletCharacter.LFunction χ ρ = 0 := fun ρ => by
    simp only [S_in, S, Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hd, hi1, hi2⟩
      have h0 := (hdi.mp hd).2; have hpos : 0 < ρ.im := by linarith
      have hr0 : 0 < ρ.re := by by_contra h; exact completedLFunction_ne_zero_of_re_le_zero hχ (not_lt.mp h) hpos h0
      have hr1 : ρ.re < 1 := by by_contra h; exact completedLFunction_ne_zero_of_one_le_re χ (not_lt.mp h) (fun h1 => by rw [h1, one_im] at hpos; linarith) h0
      dsimp only [Λ] at h0
      rw [completedLFunction_eq_mul χ hr0 (fun h1 => by rw [h1, zero_im] at hpos; linarith)] at h0
      exact ⟨hr0, hr1, hi1, hi2, (mul_eq_zero.mp h0).resolve_left (gammaFactor_ne_zero χ hr0)⟩
    · rintro ⟨hr0, hr1, hi1, hi2, hL0⟩
      refine ⟨hdi.mpr ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩, hi1, hi2⟩
      dsimp only [Λ]
      rw [completedLFunction_eq_mul χ hr0 (fun h1 => by rw [h1, zero_im] at hi1; linarith), hL0, mul_zero]
  have hsup : Function.support ((nontrivialZeros (DirichletCharacter.LFunction χ) t₀ T).indicator (analyticOrderNatAt (DirichletCharacter.LFunction χ))) ⊆ S_in := fun ρ hρ => by
    have hmem : ρ ∈ nontrivialZeros (DirichletCharacter.LFunction χ) t₀ T := by by_contra h; exact hρ (indicator_of_notMem h _)
    obtain ⟨hL0, hr0, hr1, hi1, hi2⟩ := hmem
    have hilt : ρ.im < T := lt_of_le_of_ne hi2 fun h => hnoT ρ h (by
      rw [completedLFunction_eq_mul χ hr0 (fun h1 => by rw [h1, zero_im] at hi1; linarith), hL0, mul_zero])
    rw [Finset.mem_coe, hS_in_iff]; exact ⟨hr0, hr1, hi1, hilt, hL0⟩
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ hsup]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨hr0, hr1, hi1, hi2, hL0⟩ := (hS_in_iff ρ).mp hρ
  have hmem : ρ ∈ nontrivialZeros (DirichletCharacter.LFunction χ) t₀ T := ⟨hL0, hr0, hr1, hi1, hi2.le⟩
  rw [indicator_of_mem hmem]; exact ord_completedLFunction_eq χ hr0 (by linarith)

lemma rvm_good_height {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ.IsPrimitive) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ T' : ℝ, 5 ≤ T' →
      (∀ z : ℂ, z.im = T' → DirichletCharacter.completedLFunction χ z ≠ 0) →
      |((N (DirichletCharacter.LFunction χ) 0 T' : ℝ) - T' * (Real.log T' / (2 * π)))| ≤ C₁ * T' := by
  obtain ⟨t₀, ⟨ht0, ht0'⟩, hno0⟩ := exists_zero_free_height hχ (a := 1) le_rfl
  obtain ⟨C_L2, hC_L2, hL2⟩ := norm_logDeriv_LFunction_two_le χ
  obtain ⟨C_Gi, hC_Gi, hGi⟩ := integral_re_logDeriv_Gammaℝ_shift (aχ_bounds χ).1 (aχ_bounds χ).2 ht0 (by linarith)
  obtain ⟨C_Gt, hC_Gt, hGt⟩ := norm_logDeriv_Gammaℝ_top_le (aχ_bounds χ).1 (aχ_bounds χ).2
  obtain ⟨C_B, hC_B, hB⟩ := backlund_horiz_bound hχ
  let Λ := DirichletCharacter.completedLFunction χ
  let N_bot : ℕ := N (DirichletCharacter.LFunction χ) 0 t₀
  let B₀ : ℝ := |(∫ x in (-1 : ℝ)..2, logDeriv Λ ((x : ℂ) + (t₀ : ℂ) * I)).im|
  let C_hor : ℝ := 6 * C_Gt + 4 * C_B
  let C₁ : ℝ := (C_Gi + C_L2 + |Real.log (M : ℝ)|) / π + (C_hor + B₀) / (2 * π) + (N_bot : ℝ) + 1
  refine ⟨C₁, by positivity, fun T' hT' hnoT => ?_⟩
  let v (y : ℝ) : ℝ := (logDeriv Λ ((2 : ℂ) + (y : ℂ) * I)).re
  let vG (y : ℝ) : ℝ := (logDeriv Gammaℝ ((2 : ℂ) + (y : ℂ) * I + (aχ χ : ℂ))).re
  let w (x : ℝ) : ℝ := (logDeriv Λ ((x : ℂ) + (T' : ℂ) * I)).im
  let r (x : ℝ) : ℝ := (logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (T' : ℂ) * I)).im
  let IV : ℝ := ∫ y in t₀..T', v y
  let H : ℝ := ((∫ x in (-1 : ℝ)..2, logDeriv Λ ((x : ℂ) + (t₀ : ℂ) * I)) -
    (∫ x in (-1 : ℝ)..2, logDeriv Λ ((x : ℂ) + (T' : ℂ) * I))).im
  have hrect := congrArg Complex.im (rectInt_logDeriv_completedLFunction hχ ht0 (by linarith) hno0 hnoT)
  rw [show (2 * π * I * (N (DirichletCharacter.LFunction χ) t₀ T' : ℂ)).im =
      2 * π * (N (DirichletCharacter.LFunction χ) t₀ T' : ℝ) by simp] at hrect
  have hΛa := completedLFunction_analyticOn_uhp χ
  have hcv : ∀ x : ℝ, (x = -1 ∨ x = 2) → ContinuousOn (fun y : ℝ => logDeriv Λ ((x : ℂ) + (y : ℂ) * I)) (Icc t₀ T') := fun x hx =>
    (hΛa.deriv.continuousOn.comp (by fun_prop) fun y hy => by show 0 < ((x : ℂ) + (y : ℂ) * I).im; simp; linarith [hy.1]).div
      (hΛa.continuousOn.comp (by fun_prop) fun y hy => by show 0 < ((x : ℂ) + (y : ℂ) * I).im; simp; linarith [hy.1])
      fun y hy => by
        have hy0 : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp; linarith [hy.1]
        rcases hx with rfl | rfl
        · exact completedLFunction_ne_zero_of_re_le_zero hχ (by simp) hy0
        · exact completedLFunction_ne_zero_of_one_le_re χ (by simp) (fun h1 => by rw [h1, one_im] at hy0; linarith)
  have hc2 : IntervalIntegrable (fun y : ℝ => logDeriv Λ ((2 : ℂ) + (y : ℂ) * I)) volume t₀ T' :=
    ((by simpa using hcv 2 (Or.inr rfl) : ContinuousOn _ (Icc t₀ T')).mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
  have hcm1 : IntervalIntegrable (fun y : ℝ => logDeriv Λ ((-1 : ℂ) + (y : ℂ) * I)) volume t₀ T' :=
    ((by simpa using hcv (-1) (Or.inl rfl) : ContinuousOn _ (Icc t₀ T')).mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
  have hv_int : IntervalIntegrable v volume t₀ T' :=
    (continuous_re.comp_continuousOn ((by simpa using hcv 2 (Or.inr rfl) : ContinuousOn _ (Icc t₀ T')).mono (by rw [uIcc_of_le (by linarith)]))).intervalIntegrable
  have hvert : ((∫ y in t₀..T', logDeriv Λ ((2 : ℂ) + (y : ℂ) * I)) -
      (∫ y in t₀..T', logDeriv Λ ((-1 : ℂ) + (y : ℂ) * I))).re = 2 * IV + Real.log (M : ℝ) * (T' - t₀) := by
    rw [← intervalIntegral.integral_sub hc2 hcm1]
    have hrc := reCLM.intervalIntegral_comp_comm (hc2.sub hcm1)
    change reCLM (∫ y in t₀..T', (logDeriv Λ ((2 : ℂ) + (y : ℂ) * I) - logDeriv Λ ((-1 : ℂ) + (y : ℂ) * I))) = _
    rw [← hrc]
    have hsym : EqOn (fun y : ℝ => reCLM (logDeriv Λ ((2 : ℂ) + (y : ℂ) * I) - logDeriv Λ ((-1 : ℂ) + (y : ℂ) * I)))
        (fun y : ℝ => 2 * v y + Real.log (M : ℝ)) (uIcc t₀ T') := fun y hy => by
      dsimp only
      rw [uIcc_of_le (by linarith)] at hy
      have him : 0 < ((2 : ℂ) + (y : ℂ) * I).im := by simp; linarith [hy.1]
      have hne : Λ ((2 : ℂ) + (y : ℂ) * I) ≠ 0 := completedLFunction_ne_zero_of_one_le_re χ (by simp) (fun h1 => by rw [h1, one_im] at him; linarith)
      rw [reCLM_apply, show (-1 : ℂ) + (y : ℂ) * I = 1 - conj ((2 : ℂ) + (y : ℂ) * I) by apply Complex.ext <;> simp; norm_num,
        logDeriv_completedLFunction_sym hχ him hne]
      dsimp only [v, Λ]; simp only [sub_re, neg_re, ofReal_re, conj_re]; ring
    rw [intervalIntegral.integral_congr hsym, intervalIntegral.integral_add (hv_int.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [IV]; ring
  have hvert_est : |IV - (1 / 2) * T' * Real.log T'| ≤ (C_Gi + C_L2) * T' := by
    have hcont_G : Continuous vG := continuous_re.comp (continuous_logDeriv_Gammaℝ_vert (aχ_bounds χ).1)
    have hrem_bd : ∀ y ∈ Icc t₀ T', |v y - vG y| ≤ C_L2 := fun y hy => by
      let z : ℂ := (2 : ℂ) + (y : ℂ) * I
      have heq : v y - vG y = (logDeriv (DirichletCharacter.LFunction χ) z).re := by
        dsimp only [v, vG]
        rw [logDeriv_completedLFunction_eq χ (s := z) (by simp [z]) (by simp [z]; linarith [hy.1])
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr fun h => by have := congrArg im h; simp [z] at this; linarith [hy.1]) (by simp [z]))]
        simp [z]
      rw [heq]; exact (abs_re_le_norm _).trans (hL2 y)
    have hrem_int : |IV - ∫ y in t₀..T', vG y| ≤ C_L2 * (T' - t₀) := by
      rw [← intervalIntegral.integral_sub hv_int (hcont_G.intervalIntegrable _ _)]
      exact (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans <|
        (intervalIntegral.integral_mono_on (g := fun _ => C_L2) (by linarith) (hv_int.sub (hcont_G.intervalIntegrable _ _)).abs
          intervalIntegrable_const hrem_bd).trans_eq (by simp; ring)
    have hG' : |(∫ y in t₀..T', vG y) - 1 / 2 * T' * Real.log T'| ≤ C_Gi * T' := hGi T' hT'
    have htr := abs_add_le (IV - ∫ y in t₀..T', vG y) ((∫ y in t₀..T', vG y) - 1 / 2 * T' * Real.log T')
    rw [sub_add_sub_cancel] at htr; nlinarith
  have hctop : Continuous (fun x : ℝ => logDeriv Λ ((x : ℂ) + (T' : ℂ) * I)) :=
    (hΛa.deriv.continuousOn.comp_continuous (by fun_prop) fun _ => by simp; linarith).div
      (hΛa.continuousOn.comp_continuous (by fun_prop) fun _ => by simp; linarith) fun _ => hnoT _ (by simp)
  have htop_sym : (∫ x in (-1 : ℝ)..2, logDeriv Λ ((x : ℂ) + (T' : ℂ) * I)).im = 2 * ∫ x in (1 / 2 : ℝ)..2, w x := by
    have hic := imCLM.intervalIntegral_comp_comm (hctop.intervalIntegrable (μ := volume) (-1) 2)
    change imCLM (∫ x in (-1 : ℝ)..2, logDeriv Λ ((x : ℂ) + (T' : ℂ) * I)) = _
    rw [← hic]; simp only [imCLM_apply]
    have hcw : Continuous w := continuous_im.comp hctop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcw.intervalIntegrable (-1) (1 / 2)) (hcw.intervalIntegrable (1 / 2) 2)]
    have hleft : ∫ x in (-1 : ℝ)..(1 / 2), w x = ∫ x in (1 / 2 : ℝ)..2, w x := by
      have hsym_x : ∀ x : ℝ, w x = w (1 - x) := fun x => by
        dsimp only [w, Λ]
        have hne : DirichletCharacter.completedLFunction χ (((1 - x : ℝ) : ℂ) + (T' : ℂ) * I) ≠ 0 := hnoT _ (by simp)
        rw [show (x : ℂ) + (T' : ℂ) * I = 1 - conj (((1 - x : ℝ) : ℂ) + (T' : ℂ) * I) by apply Complex.ext <;> simp,
          logDeriv_completedLFunction_sym hχ (by simp; linarith) hne]
        simp only [sub_im, neg_im, ofReal_im, conj_im, neg_zero, zero_sub, neg_neg]
      rw [show (∫ x in (-1 : ℝ)..(1 / 2), w x) = ∫ x in (-1 : ℝ)..(1 / 2), w (1 - x) from
        intervalIntegral.integral_congr fun x _ => hsym_x x]
      have hsub := intervalIntegral.integral_comp_sub_left w (1 : ℝ) (a := (-1 : ℝ)) (b := 1 / 2)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) - (-1) = 2 by norm_num] at hsub; exact hsub
    rw [hleft]; ring
  have htop_abs : |(∫ x in (-1 : ℝ)..2, logDeriv Λ ((x : ℂ) + (T' : ℂ) * I)).im| ≤ C_hor * T' := by
    rw [htop_sym, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hL_ne : ∀ x ∈ Icc (1 / 2 : ℝ) 2, DirichletCharacter.LFunction χ ((x : ℂ) + (T' : ℂ) * I) ≠ 0 := fun x hx h0 =>
      hnoT ((x : ℂ) + (T' : ℂ) * I) (by simp) (by
        rw [completedLFunction_eq_mul χ (by simp; linarith [hx.1]) (fun h => by have := congrArg im h; simp at this; linarith), h0, mul_zero])
    have hne1 : ∀ x : ℝ, (x : ℂ) + (T' : ℂ) * I ≠ 1 := fun x h => by have := congrArg im h; simp at this; linarith
    have hLa' : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | z ≠ 1} :=
      DifferentiableOn.analyticOnNhd (fun z hz => (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt) isOpen_ne
    have hr_int : IntervalIntegrable r volume (1 / 2) 2 :=
      ((continuous_im.comp_continuousOn ((hLa'.deriv.continuousOn.comp (by fun_prop) fun x _ => hne1 x).div
        (hLa'.continuousOn.comp (by fun_prop) fun x _ => hne1 x) hL_ne)).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
    have hw_int : IntervalIntegrable w volume (1 / 2) 2 := (continuous_im.comp hctop).intervalIntegrable _ _
    have hlog_le : Real.log (T' + 2) ≤ 2 * T' := by linarith [Real.log_le_sub_one_of_pos (show 0 < T' + 2 by linarith)]
    have hrem_bd : ∀ x ∈ Icc (1 / 2 : ℝ) 2, |w x - r x| ≤ C_Gt * Real.log (T' + 2) := fun x hx => by
      let z : ℂ := (x : ℂ) + (T' : ℂ) * I
      have heq : w x - r x = (logDeriv Gammaℝ (z + (aχ χ : ℂ))).im := by
        change (logDeriv Λ z).im - (logDeriv (DirichletCharacter.LFunction χ) z).im = _
        rw [logDeriv_completedLFunction_eq χ (s := z) (by simp [z]; linarith [hx.1]) (by simp [z]; linarith) (hL_ne x hx)]
        simp only [add_im, add_sub_cancel_right]
      rw [heq]; exact (abs_im_le_norm _).trans (hGt T' hT' x hx)
    have hrem_int : |(∫ x in (1 / 2 : ℝ)..2, w x) - ∫ x in (1 / 2 : ℝ)..2, r x| ≤ (3 / 2) * C_Gt * Real.log (T' + 2) := by
      rw [← intervalIntegral.integral_sub hw_int hr_int]
      exact (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans <|
        (intervalIntegral.integral_mono_on (g := fun _ => C_Gt * Real.log (T' + 2)) (by norm_num) (hw_int.sub hr_int).abs intervalIntegrable_const hrem_bd).trans_eq (by simp; ring)
    have hB' : |∫ x in (1 / 2 : ℝ)..2, r x| ≤ C_B * Real.log (T' + 2) := hB T' (by linarith) hL_ne
    have htr := abs_add_le ((∫ x in (1 / 2 : ℝ)..2, w x) - ∫ x in (1 / 2 : ℝ)..2, r x) (∫ x in (1 / 2 : ℝ)..2, r x)
    rw [sub_add_cancel] at htr; dsimp only [C_hor]; nlinarith
  have hH_abs : |H| ≤ B₀ + C_hor * T' := by
    dsimp only [H, B₀]; rw [sub_im]; exact (abs_sub _ _).trans (add_le_add le_rfl htop_abs)
  have hrect_im : (rectInt (logDeriv Λ) (-1) 2 t₀ T').im = H + 2 * IV + Real.log (M : ℝ) * (T' - t₀) := by
    unfold rectInt; simp only [add_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add, ofReal_ofNat, ofReal_neg, ofReal_one]
    dsimp only [H]; rw [hvert]; ring
  rw [hrect_im] at hrect
  have hNsplit : (N (DirichletCharacter.LFunction χ) 0 T' : ℝ) = (N_bot : ℝ) + (N (DirichletCharacter.LFunction χ) t₀ T' : ℝ) := by
    exact_mod_cast N_add hχ (by linarith) (by linarith)
  have hdiff : 2 * π * ((N (DirichletCharacter.LFunction χ) 0 T' : ℝ) - T' * (Real.log T' / (2 * π))) =
      2 * (IV - (1 / 2) * T' * Real.log T') + Real.log (M : ℝ) * (T' - t₀) + H + 2 * π * (N_bot : ℝ) := by
    have : 2 * π * (T' * (Real.log T' / (2 * π))) = T' * Real.log T' := by field_simp [pi_ne_zero]
    rw [hNsplit]; linarith
  have h2pi : 0 < 2 * π := by positivity
  have habs : 2 * π * |(N (DirichletCharacter.LFunction χ) 0 T' : ℝ) - T' * (Real.log T' / (2 * π))| ≤
      2 * ((C_Gi + C_L2) * T') + |Real.log (M : ℝ)| * T' + (B₀ + C_hor * T') + 2 * π * (N_bot : ℝ) := by
    have hlhs : 2 * π * |(N (DirichletCharacter.LFunction χ) 0 T' : ℝ) - T' * (Real.log T' / (2 * π))| =
        |2 * (IV - (1 / 2) * T' * Real.log T') + Real.log (M : ℝ) * (T' - t₀) + H + 2 * π * (N_bot : ℝ)| := by
      rw [← hdiff, abs_mul, abs_of_pos h2pi]
    rw [hlhs]
    have ha1 := abs_add_le (2 * (IV - 1 / 2 * T' * Real.log T') + Real.log (M : ℝ) * (T' - t₀) + H) (2 * π * (N_bot : ℝ))
    have ha2 := abs_add_le (2 * (IV - 1 / 2 * T' * Real.log T') + Real.log (M : ℝ) * (T' - t₀)) H
    have ha3 := abs_add_le (2 * (IV - 1 / 2 * T' * Real.log T')) (Real.log (M : ℝ) * (T' - t₀))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos (by linarith : 0 < T' - t₀)] at ha3
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * (N_bot : ℝ))] at ha1
    have hlogM : |Real.log (M : ℝ)| * (T' - t₀) ≤ |Real.log (M : ℝ)| * T' := by nlinarith [abs_nonneg (Real.log (M : ℝ))]
    linarith
  have hfin : 2 * ((C_Gi + C_L2) * T') + |Real.log (M : ℝ)| * T' + (B₀ + C_hor * T') + 2 * π * (N_bot : ℝ) ≤ 2 * π * (C₁ * T') := by
    have hC1 : 2 * π * (C₁ * T') = 2 * (C_Gi + C_L2 + |Real.log (M : ℝ)|) * T' + (C_hor + B₀) * T' + 2 * π * (N_bot : ℝ) * T' + 2 * π * T' := by
      dsimp only [C₁]; field_simp [pi_ne_zero]
    nlinarith [show (0 : ℝ) ≤ |Real.log (M : ℝ)| * T' by positivity,
      show (0 : ℝ) ≤ B₀ by positivity, show (0 : ℝ) ≤ 2 * π * (N_bot : ℝ) by positivity, show (0 : ℝ) ≤ 2 * π * T' by positivity]
  exact le_of_mul_le_mul_left (habs.trans hfin) h2pi

lemma rvm_O_T {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 6 ≤ T →
      |((N (DirichletCharacter.LFunction χ) 0 T : ℝ) - T * (Real.log T / (2 * π)))| ≤ C * T := by
  obtain ⟨C₁, hC₁, hgood⟩ := rvm_good_height hχ
  refine ⟨2 * C₁ + 2, by positivity, fun T hT => ?_⟩
  obtain ⟨T₁, ⟨hT₁_lo, hT₁_hi⟩, hnoT₁⟩ := exists_zero_free_height hχ (a := T - 1) (by linarith)
  obtain ⟨T₂, ⟨hT₂_lo, hT₂_hi⟩, hnoT₂⟩ := exists_zero_free_height hχ (a := T) (by linarith)
  have hNT₁ : (N (DirichletCharacter.LFunction χ) 0 T₁ : ℝ) ≤ (N (DirichletCharacter.LFunction χ) 0 T : ℝ) := by
    exact_mod_cast N_mono hχ (by linarith) (by linarith)
  have hNT₂ : (N (DirichletCharacter.LFunction χ) 0 T : ℝ) ≤ (N (DirichletCharacter.LFunction χ) 0 T₂ : ℝ) := by
    exact_mod_cast N_mono hχ (by linarith) hT₂_lo
  have hg₁ := abs_le.mp (hgood T₁ (by linarith) hnoT₁)
  have hg₂ := abs_le.mp (hgood T₂ (by linarith) hnoT₂)
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogT_le : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos (show 0 < T by linarith)]
  have h2pi_ge : 1 ≤ 2 * π := by have := pi_gt_three; linarith
  have hmain_lo : T * (Real.log T / (2 * π)) - T₁ * (Real.log T₁ / (2 * π)) ≤ T := by
    have hlog_d : Real.log T - Real.log T₁ ≤ 1 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have hdiv : T / T₁ ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      exact (Real.log_le_log (div_pos (by linarith) (by linarith)) hdiv).trans ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
    have h1 : T * Real.log T - T₁ * Real.log T₁ = (T - T₁) * Real.log T + T₁ * (Real.log T - Real.log T₁) := by ring
    have h2 : T * Real.log T - T₁ * Real.log T₁ ≤ 2 * T := by rw [h1]; nlinarith
    have h3 : T * (Real.log T / (2 * π)) - T₁ * (Real.log T₁ / (2 * π)) = (T * Real.log T - T₁ * Real.log T₁) / (2 * π) := by ring
    rw [h3, div_le_iff₀ (by positivity)]; have := pi_gt_three; nlinarith
  have hmain_hi : T₂ * (Real.log T₂ / (2 * π)) - T * (Real.log T / (2 * π)) ≤ T := by
    have hlog_d : Real.log T₂ - Real.log T ≤ 1 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have hdiv : T₂ / T ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      exact (Real.log_le_log (div_pos (by linarith) (by linarith)) hdiv).trans ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
    have h1 : T₂ * Real.log T₂ - T * Real.log T = (T₂ - T) * Real.log T + T₂ * (Real.log T₂ - Real.log T) := by ring
    have h2 : T₂ * Real.log T₂ - T * Real.log T ≤ 3 * T := by rw [h1]; nlinarith
    have h3 : T₂ * (Real.log T₂ / (2 * π)) - T * (Real.log T / (2 * π)) = (T₂ * Real.log T₂ - T * Real.log T) / (2 * π) := by ring
    rw [h3, div_le_iff₀ (by positivity)]; have := pi_gt_three; nlinarith
  rw [abs_le]; constructor <;> nlinarith

/- Section 6: Target Theorems -/

theorem rvm_one_hundred :
    ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    Tendsto (fun T : ℝ => (N (DirichletCharacter.LFunction χ) 0 T : ℝ) /
      (T * (Real.log T / (2 * Real.pi)))) atTop (𝓝 1) := by
  intro M _ χ hχ
  obtain ⟨C, hC, hbd⟩ := rvm_O_T hχ
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 6 (Real.exp (2 * π * C / ε + 1)), fun T hT => ?_⟩
  have hT6 : 6 ≤ T := (le_max_left _ _).trans hT
  have hTexp : Real.exp (2 * π * C / ε + 1) ≤ T := (le_max_right _ _).trans hT
  have hlog : 2 * π * C / ε + 1 ≤ Real.log T := by
    rw [← Real.log_exp (2 * π * C / ε + 1)]
    exact Real.log_le_log (Real.exp_pos _) hTexp
  have hlog_pos : 0 < Real.log T := by linarith [show 0 < 2 * π * C / ε by positivity]
  have hden_pos : 0 < T * (Real.log T / (2 * π)) := by positivity
  rw [Real.dist_eq, show (N (DirichletCharacter.LFunction χ) 0 T : ℝ) / (T * (Real.log T / (2 * π))) - 1 =
      ((N (DirichletCharacter.LFunction χ) 0 T : ℝ) - T * (Real.log T / (2 * π))) / (T * (Real.log T / (2 * π))) by
    field_simp [hden_pos.ne']]
  rw [abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
  have hε_lt : 2 * π * C < ε * Real.log T := by
    have : 2 * π * C / ε < Real.log T := by linarith
    rw [mul_comm ε]; exact (div_lt_iff₀ hε).mp this
  have hCT : C * T < ε * (T * (Real.log T / (2 * π))) := by
    have h1 : ε * (T * (Real.log T / (2 * π))) = T * (ε * Real.log T) / (2 * π) := by ring
    rw [h1, lt_div_iff₀ (by positivity)]
    nlinarith [pi_pos]
  exact (hbd T hT6).trans_lt hCT

theorem rvm_dyadic :
    ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ B : ℝ, ∀ᶠ T : ℝ in atTop,
      B ≤ N (DirichletCharacter.LFunction χ) T (2 * T) ∧
      T * (Real.log T / (2 * Real.pi)) ≤ 3 / 2 * N (DirichletCharacter.LFunction χ) T (2 * T) := by
  intro M _ χ hχ B
  obtain ⟨C, hC, hbd⟩ := rvm_O_T hχ
  refine Filter.eventually_atTop.mpr ⟨max (max 6 (Real.exp (2 * π * (9 * C + 1)))) (2 * max B 0 + 1), fun T hT => ?_⟩
  have hT6 : 6 ≤ T := (le_max_left 6 _).trans ((le_max_left _ _).trans hT)
  have hTexp : Real.exp (2 * π * (9 * C + 1)) ≤ T := (le_max_right 6 _).trans ((le_max_left _ _).trans hT)
  have hTB : 2 * max B 0 + 1 ≤ T := (le_max_right _ _).trans hT
  have hlog : 2 * π * (9 * C + 1) ≤ Real.log T := by
    rw [← Real.log_exp (2 * π * (9 * C + 1))]
    exact Real.log_le_log (Real.exp_pos _) hTexp
  have hNsplit : (N (DirichletCharacter.LFunction χ) 0 (2 * T) : ℝ) =
      (N (DirichletCharacter.LFunction χ) 0 T : ℝ) + (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) := by
    exact_mod_cast N_add hχ (by linarith) (by linarith)
  have h1 := abs_le.mp (hbd T hT6)
  have h2 := abs_le.mp (hbd (2 * T) (by linarith))
  have hlog2T : Real.log (2 * T) = Real.log 2 + Real.log T := Real.log_mul (by norm_num) (by linarith)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmain : (2 * T) * (Real.log (2 * T) / (2 * π)) - T * (Real.log T / (2 * π)) ≥ T * (Real.log T / (2 * π)) := by
    rw [hlog2T]
    have h3 : (2 * T) * ((Real.log 2 + Real.log T) / (2 * π)) - T * (Real.log T / (2 * π)) =
        T * (Real.log T / (2 * π)) + T * (Real.log 2 / π) := by ring
    rw [h3]; nlinarith [show 0 ≤ T * (Real.log 2 / π) by positivity]
  have hdyad : T * (Real.log T / (2 * π)) - 3 * C * T ≤ (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) := by
    linarith
  have h3C : 3 * C * T ≤ (1 / 3) * (T * (Real.log T / (2 * π))) := by
    have h3 : (1 / 3) * (T * (Real.log T / (2 * π))) = T * Real.log T / (6 * π) := by ring
    rw [h3, le_div_iff₀ (by positivity)]; nlinarith [pi_pos]
  have hN_ge : (2 / 3) * (T * (Real.log T / (2 * π))) ≤ (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) := by
    linarith
  have h2pi_le : 2 * π ≤ Real.log T := by nlinarith [pi_pos]
  have hlog_div : 1 ≤ Real.log T / (2 * π) := (one_le_div (by positivity)).mpr h2pi_le
  have hB_le : B ≤ (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) := by
    have : B ≤ max B 0 := le_max_left B 0
    have : 0 ≤ max B 0 := le_max_right B 0
    nlinarith
  exact ⟨hB_le, by linarith⟩

end OMA_DirichletRvM

theorem OMA.solution : OMA.R_DirichletCharacter_distinct_prop_one_hundred_R1.H3 :=
  OMA_DirichletRvM.rvm_one_hundred
