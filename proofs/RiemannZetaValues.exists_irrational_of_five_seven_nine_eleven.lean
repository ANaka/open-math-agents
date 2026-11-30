import FormalConjectures.Wikipedia.RiemannZetaValues
import Mathlib

/-!
Compact proof of Zudilin's 2001 theorem: at least one of ζ(5), ζ(7), ζ(9), ζ(11) is irrational.
-/

namespace OMA_Zudilin

namespace Sec1

open Complex Real Set Filter Topology MeasureTheory Metric Finset
open scoped BigOperators ComplexConjugate

/- Section 1: Rectangle Cauchy formula, Newman Tauberian theorem, and Prime Number Theorem -/

noncomputable def rectInt (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, f (x + c * I)) - (∫ x in a..b, f (x + d * I)) +
    I * (∫ y in c..d, f (b + y * I)) - I * (∫ y in c..d, f (a + y * I))

lemma rectInt_eq_zero {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : DifferentiableOn ℂ f (uIcc a b ×ℂ uIcc c d)) : rectInt f a b c d = 0 := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f (a + c * I) (b + d * I) (by simpa using hf)
  simpa [rectInt, smul_eq_mul] using h

lemma rectInt_sub {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ ↦ f (x + c * I)) volume a b)
    (hf2 : IntervalIntegrable (fun x : ℝ ↦ f (x + d * I)) volume a b)
    (hf3 : IntervalIntegrable (fun y : ℝ ↦ f (b + y * I)) volume c d)
    (hf4 : IntervalIntegrable (fun y : ℝ ↦ f (a + y * I)) volume c d)
    (hg1 : IntervalIntegrable (fun x : ℝ ↦ g (x + c * I)) volume a b)
    (hg2 : IntervalIntegrable (fun x : ℝ ↦ g (x + d * I)) volume a b)
    (hg3 : IntervalIntegrable (fun y : ℝ ↦ g (b + y * I)) volume c d)
    (hg4 : IntervalIntegrable (fun y : ℝ ↦ g (a + y * I)) volume c d) :
    rectInt (fun z ↦ f z - g z) a b c d = rectInt f a b c d - rectInt g a b c d := by
  simp only [rectInt, intervalIntegral.integral_sub hf1 hg1, intervalIntegral.integral_sub hf2 hg2,
    intervalIntegral.integral_sub hf3 hg3, intervalIntegral.integral_sub hf4 hg4]; ring

lemma rectInt_const_mul (α : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectInt (fun z ↦ α * f z) a b c d = α * rectInt f a b c d := by
  simp only [rectInt, intervalIntegral.integral_const_mul]; ring

lemma rectInt_inv {a b c d : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    rectInt (fun z ↦ 1 / z) a b c d = 2 * π * I := by
  have hhor (y : ℝ) (hy : y ≠ 0) :
      (∫ x in a..b, (1 : ℂ) / (x + y * I)) =
        ((Real.log (b ^ 2 + y ^ 2) / 2 : ℝ) - I * (Real.arctan (b / y) : ℝ)) -
        ((Real.log (a ^ 2 + y ^ 2) / 2 : ℝ) - I * (Real.arctan (a / y) : ℝ)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ ((Real.log (t ^ 2 + y ^ 2) / 2 : ℝ) : ℂ) - I * (Real.arctan (t / y) : ℂ))
      (f' := fun x : ℝ ↦ (1 : ℂ) / (x + y * I)) (fun x _ ↦ ?_) ?_
    · have hpos : 0 < x ^ 2 + y ^ 2 := by nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x]
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (t ^ 2 + y ^ 2) / 2) (x / (x ^ 2 + y ^ 2)) x :=
        ((((hasDerivAt_pow 2 x).add_const (y ^ 2)).log hpos.ne').div_const 2).congr_deriv (by field_simp [hpos.ne']; ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / y)) (y / (x ^ 2 + y ^ 2)) x :=
        ((hasDerivAt_id x).div_const y).arctan.congr_deriv (by dsimp only [id]; field_simp [hy, hpos.ne']; ring)
      have h3 : HasDerivAt (fun t : ℝ ↦ ((Real.log (t ^ 2 + y ^ 2) / 2 : ℝ) : ℂ) - I * (Real.arctan (t / y) : ℂ))
          (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) - I * ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) x :=
        h1.ofReal_comp.sub (h2.ofReal_comp.const_mul I)
      refine h3.congr_deriv ?_
      have hne : (x : ℂ) + y * I ≠ 0 := fun h ↦ hy (by have := congrArg im h; simp at this; exact this)
      have hsq : ((x : ℂ) + y * I) * ((x : ℂ) - y * I) = ((x ^ 2 + y ^ 2 : ℝ) : ℂ) := by push_cast; ring_nf; rw [I_sq]; ring
      apply mul_left_cancel₀ hne; rw [mul_one_div_cancel hne]
      calc ((x : ℂ) + y * I) * (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) - I * ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ))
          = (((x : ℂ) + y * I) * ((x : ℂ) - y * I)) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ) := by push_cast; ring
        _ = 1 := by rw [hsq, div_self (ofReal_ne_zero.mpr hpos.ne')]
    · exact (continuous_const.div (continuous_ofReal.add continuous_const) fun x h ↦
        hy (by have := congrArg im h; simp at this; exact this)).intervalIntegrable a b
  have hver (x : ℝ) (hx : x ≠ 0) :
      I * (∫ y in c..d, (1 : ℂ) / (x + y * I)) =
        ((Real.log (x ^ 2 + d ^ 2) / 2 : ℝ) + I * (Real.arctan (d / x) : ℝ)) -
        ((Real.log (x ^ 2 + c ^ 2) / 2 : ℝ) + I * (Real.arctan (c / x) : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ ((Real.log (x ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) + I * (Real.arctan (t / x) : ℂ))
      (f' := fun y : ℝ ↦ I * ((1 : ℂ) / (x + y * I))) (fun y _ ↦ ?_) ?_
    · have hpos : 0 < x ^ 2 + y ^ 2 := by nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (x ^ 2 + t ^ 2) / 2) (y / (x ^ 2 + y ^ 2)) y :=
        ((((hasDerivAt_pow 2 y).const_add (x ^ 2)).log hpos.ne').div_const 2).congr_deriv (by field_simp [hpos.ne']; ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / x)) (x / (x ^ 2 + y ^ 2)) y :=
        ((hasDerivAt_id y).div_const x).arctan.congr_deriv (by dsimp only [id]; field_simp [hx, hpos.ne'])
      have h3 : HasDerivAt (fun t : ℝ ↦ ((Real.log (x ^ 2 + t ^ 2) / 2 : ℝ) : ℂ) + I * (Real.arctan (t / x) : ℂ))
          (((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + I * ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) y :=
        h1.ofReal_comp.add (h2.ofReal_comp.const_mul I)
      refine h3.congr_deriv ?_
      have hne : (x : ℂ) + y * I ≠ 0 := fun h ↦ hx (by have := congrArg re h; simp at this; exact this)
      have hsq : ((x : ℂ) + y * I) * ((x : ℂ) - y * I) = ((x ^ 2 + y ^ 2 : ℝ) : ℂ) := by push_cast; ring_nf; rw [I_sq]; ring
      apply mul_left_cancel₀ hne
      rw [show ((x : ℂ) + y * I) * (I * (1 / ((x : ℂ) + y * I))) = I by field_simp [hne]]
      calc ((x : ℂ) + y * I) * (((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + I * ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ))
          = I * (((x : ℂ) + y * I) * ((x : ℂ) - y * I)) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ) := by
              push_cast; ring_nf; rw [show I ^ 3 = -I by linear_combination I * I_sq, I_sq]; ring
        _ = I := by rw [hsq, mul_div_cancel_right₀ I (ofReal_ne_zero.mpr hpos.ne')]
    · exact (continuous_const.mul (continuous_const.div (continuous_const.add (continuous_ofReal.mul continuous_const))
        fun y h ↦ hx (by have := congrArg re h; simp at this; exact this))).intervalIntegrable c d
  unfold rectInt
  rw [hhor c hc.ne, hhor d hd.ne', hver b hb.ne', hver a ha.ne]
  have h1 : Real.arctan (b / d) + Real.arctan (d / b) = π / 2 := by have := Real.arctan_inv_of_pos (div_pos hb hd); rw [inv_div] at this; linarith
  have h2 : Real.arctan (b / (-c)) + Real.arctan ((-c) / b) = π / 2 := by have := Real.arctan_inv_of_pos (div_pos hb (neg_pos.mpr hc)); rw [inv_div] at this; linarith
  have h3 : Real.arctan ((-a) / d) + Real.arctan (d / (-a)) = π / 2 := by have := Real.arctan_inv_of_pos (div_pos (neg_pos.mpr ha) hd); rw [inv_div] at this; linarith
  have h4 : Real.arctan ((-a) / (-c)) + Real.arctan ((-c) / (-a)) = π / 2 := by have := Real.arctan_inv_of_pos (div_pos (neg_pos.mpr ha) (neg_pos.mpr hc)); rw [inv_div] at this; linarith
  have hcomb : Real.arctan (b / d) - Real.arctan (a / d) - Real.arctan (b / c) + Real.arctan (a / c) +
      Real.arctan (d / b) - Real.arctan (c / b) - Real.arctan (d / a) + Real.arctan (c / a) = 2 * π := by
    have ha1 : Real.arctan (a / d) = -Real.arctan ((-a) / d) := by rw [← Real.arctan_neg, neg_div, neg_neg]
    have ha2 : Real.arctan (b / c) = -Real.arctan (b / (-c)) := by rw [← Real.arctan_neg, ← div_neg, neg_neg]
    have ha3 : Real.arctan (a / c) = Real.arctan ((-a) / (-c)) := by rw [neg_div_neg_eq]
    have ha4 : Real.arctan (c / b) = -Real.arctan ((-c) / b) := by rw [← Real.arctan_neg, neg_div, neg_neg]
    have ha5 : Real.arctan (d / a) = -Real.arctan (d / (-a)) := by rw [← Real.arctan_neg, ← div_neg, neg_neg]
    have ha6 : Real.arctan (c / a) = Real.arctan ((-c) / (-a)) := by rw [neg_div_neg_eq]
    linarith
  have hcombC : ((Real.arctan (b / d) : ℂ) - (Real.arctan (a / d) : ℂ) - (Real.arctan (b / c) : ℂ) + (Real.arctan (a / c) : ℂ) +
      (Real.arctan (d / b) : ℂ) - (Real.arctan (c / b) : ℂ) - (Real.arctan (d / a) : ℂ) + (Real.arctan (c / a) : ℂ)) = 2 * π := by
    exact_mod_cast hcomb
  linear_combination I * hcombC

lemma rectInt_div_sub_Icc {f : ℂ → ℂ} {z₀ : ℂ} {a b c d : ℝ}
    (ha : a < z₀.re) (hb : z₀.re < b) (hc : c < z₀.im) (hd : z₀.im < d)
    (hf : DifferentiableOn ℂ f (Icc a b ×ℂ Icc c d)) :
    rectInt (fun z ↦ f z / (z - z₀)) a b c d = 2 * π * I * f z₀ := by
  have hnhds : Icc a b ×ℂ Icc c d ∈ 𝓝 z₀ :=
    Filter.mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩)
      fun z hz ↦ ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hds : DifferentiableOn ℂ (dslope f z₀) (uIcc a b ×ℂ uIcc c d) := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact (differentiableOn_dslope hnhds).mpr hf
  have hsplit (z : ℂ) (hz : z ≠ z₀) : f z / (z - z₀) = dslope f z₀ z - (-(f z₀ * (1 / (z - z₀)))) := by
    have := sub_smul_dslope f z₀ z; rw [smul_eq_mul] at this
    rw [sub_neg_eq_add]; field_simp [sub_ne_zero.mpr hz]; linear_combination -this
  have hshift : rectInt (fun z ↦ 1 / (z - z₀)) a b c d = 2 * π * I := by
    have h1 (y : ℝ) : (∫ x in a..b, (1 : ℂ) / ((x : ℂ) + y * I - z₀)) =
        ∫ x in (a - z₀.re)..(b - z₀.re), (1 : ℂ) / ((x : ℂ) + (y - z₀.im : ℝ) * I) := by
      rw [← intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) + (y - z₀.im : ℝ) * I)) z₀.re]
      congr 1 with x; congr 1; apply Complex.ext <;> simp
    have h2 (x : ℝ) : (∫ y in c..d, (1 : ℂ) / ((x : ℂ) + y * I - z₀)) =
        ∫ y in (c - z₀.im)..(d - z₀.im), (1 : ℂ) / ((x - z₀.re : ℝ) + y * I) := by
      rw [← intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ (1 : ℂ) / ((x - z₀.re : ℝ) + y * I)) z₀.im]
      congr 1 with y; congr 1; apply Complex.ext <;> simp
    unfold rectInt; rw [h1 c, h1 d, h2 b, h2 a]
    exact rectInt_inv (sub_neg.mpr ha) (sub_pos.mpr hb) (sub_neg.mpr hc) (sub_pos.mpr hd)
  have hci_h (y : ℝ) (hy : y ≠ z₀.im) : ContinuousOn (fun x : ℝ ↦ f z₀ * (1 / ((x : ℂ) + y * I - z₀))) (uIcc a b) :=
    continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun x _ h ↦
      hy (by have := congrArg im (sub_eq_zero.mp h); simp at this; exact this))
  have hci_v (x : ℝ) (hx : x ≠ z₀.re) : ContinuousOn (fun y : ℝ ↦ f z₀ * (1 / ((x : ℂ) + y * I - z₀))) (uIcc c d) :=
    continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun y _ h ↦
      hx (by have := congrArg re (sub_eq_zero.mp h); simp at this; exact this))
  have hcd_h (y : ℝ) (hy : y ∈ uIcc c d) : ContinuousOn (fun x : ℝ ↦ dslope f z₀ (x + y * I)) (uIcc a b) :=
    hds.continuousOn.comp (by fun_prop) fun x hx ↦ ⟨by simpa using hx, by simpa using hy⟩
  have hcd_v (x : ℝ) (hx : x ∈ uIcc a b) : ContinuousOn (fun y : ℝ ↦ dslope f z₀ (x + y * I)) (uIcc c d) :=
    hds.continuousOn.comp (by fun_prop) fun y hy ↦ ⟨by simpa using hx, by simpa using hy⟩
  have hcongr : rectInt (fun z ↦ f z / (z - z₀)) a b c d =
      rectInt (fun z ↦ dslope f z₀ z - (-(f z₀ * (1 / (z - z₀))))) a b c d := by
    have e1 := intervalIntegral.integral_congr (μ := volume) (a := a) (b := b) fun x _ ↦
      hsplit (x + c * I) fun h ↦ hc.ne (by have := congrArg im h; simp at this; exact this)
    have e2 := intervalIntegral.integral_congr (μ := volume) (a := a) (b := b) fun x _ ↦
      hsplit (x + d * I) fun h ↦ hd.ne' (by have := congrArg im h; simp at this; exact this)
    have e3 := intervalIntegral.integral_congr (μ := volume) (a := c) (b := d) fun y _ ↦
      hsplit (b + y * I) fun h ↦ hb.ne' (by have := congrArg re h; simp at this; exact this)
    have e4 := intervalIntegral.integral_congr (μ := volume) (a := c) (b := d) fun y _ ↦
      hsplit (a + y * I) fun h ↦ ha.ne (by have := congrArg re h; simp at this; exact this)
    unfold rectInt; rw [e1, e2, e3, e4]
  rw [hcongr, rectInt_sub (hcd_h c left_mem_uIcc).intervalIntegrable (hcd_h d right_mem_uIcc).intervalIntegrable
    (hcd_v b right_mem_uIcc).intervalIntegrable (hcd_v a left_mem_uIcc).intervalIntegrable
    (hci_h c hc.ne).neg.intervalIntegrable (hci_h d hd.ne').neg.intervalIntegrable
    (hci_v b hb.ne').neg.intervalIntegrable (hci_v a ha.ne).neg.intervalIntegrable,
    rectInt_eq_zero hds, zero_sub]
  rw [show (fun z ↦ -(f z₀ * (1 / (z - z₀)))) = fun z ↦ (-f z₀) * (1 / (z - z₀)) by ext; ring,
    rectInt_const_mul, hshift]; ring

lemma rectInt_div_sub {f : ℂ → ℂ} {z₀ : ℂ} {a b c d : ℝ} {U : Set ℂ}
    (_hUo : IsOpen U) (hsub : uIcc a b ×ℂ uIcc c d ⊆ U) (hf : DifferentiableOn ℂ f U)
    (ha : a < z₀.re) (hb : z₀.re < b) (hc : c < z₀.im) (hd : z₀.im < d) :
    rectInt (fun z ↦ f z / (z - z₀)) a b c d = 2 * π * I * f z₀ :=
  rectInt_div_sub_Icc ha hb hc hd (hf.mono (by
    rwa [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hsub))

lemma newman_rect {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bd : ∀ t ≥ 0, |f t| ≤ B)
    {g : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U) (hUsub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hg_diff : DifferentiableOn ℂ g U)
    (hg_eq : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Ioi (0 : ℝ), (f t : ℂ) * cexp (-z * t)) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (f t : ℂ)) atTop (𝓝 (g 0)) := by
  let gT (T : ℝ) (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..T, (f t : ℂ) * cexp (-z * t)
  have hf_int (T : ℝ) (hT : 0 ≤ T) (z : ℂ) : IntervalIntegrable (fun t : ℝ ↦ (f t : ℂ) * cexp (-z * t)) volume 0 T := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (f t : ℂ) * cexp (-z * t)) (volume.restrict (Ioc 0 T)) :=
      (continuous_ofReal.comp_aestronglyMeasurable (hf_meas.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))).mul (by fun_prop)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine Integrable.mono' (integrableOn_const (C := B * rexp (T * |z.re|)) (hs := measure_Ioc_lt_top.ne)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
    exact mul_le_mul (hf_bd t ht.1.le) (exp_le_exp.mpr (by nlinarith [neg_le_abs z.re, ht.1, ht.2, abs_nonneg z.re])) (exp_pos _).le hB
  have hgT_diff (T : ℝ) (hT : 0 ≤ T) : Differentiable ℂ (gT T) := fun z₀ ↦ by
    let F : ℂ → ℝ → ℂ := fun z t ↦ (f t : ℂ) * cexp (-z * t)
    let F' : ℂ → ℝ → ℂ := fun z t ↦ (f t : ℂ) * (-(t : ℂ) * cexp (-z * t))
    have hF'm : AEStronglyMeasurable (F' z₀) (volume.restrict (uIoc 0 T)) := by
      rw [uIoc_of_le hT]
      exact (continuous_ofReal.comp_aestronglyMeasurable (hf_meas.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))).mul (by fun_prop)
    have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun _ ↦ B * T * rexp (T * (‖z₀‖ + 1))) (closedBall_mem_nhds z₀ zero_lt_one)
      (Eventually.of_forall fun z ↦ by rw [uIoc_of_le hT]; exact (hf_int T hT z).aestronglyMeasurable) (hf_int T hT z₀) hF'm
      (ae_of_all _ fun t ht z hz ↦ by
        rw [uIoc_of_le hT] at ht
        have hzre : -z.re ≤ ‖z₀‖ + 1 := by
          have : ‖z‖ ≤ ‖z₀‖ + 1 := by
            have := norm_add_le (z - z₀) z₀; rw [sub_add_cancel] at this; linarith [mem_closedBall_iff_norm.mp hz]
          linarith [neg_le_abs z.re, abs_re_le_norm z]
        rw [norm_mul, norm_mul, norm_neg, norm_real, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg ht.1.le,
          norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
        calc |f t| * (t * rexp (-z.re * t)) ≤ B * (T * rexp (T * (‖z₀‖ + 1))) :=
              mul_le_mul (hf_bd t ht.1.le) (mul_le_mul ht.2 (exp_le_exp.mpr (by nlinarith [ht.1, ht.2, norm_nonneg z₀])) (exp_pos _).le hT)
                (mul_nonneg ht.1.le (exp_pos _).le) hB
          _ = B * T * rexp (T * (‖z₀‖ + 1)) := by ring)
      (intervalIntegrable_const (μ := volume))
      (ae_of_all _ fun t _ z _ ↦ by
        have h1 : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) z := by simpa using ((hasDerivAt_id z).neg.mul_const (t : ℂ))
        exact (h1.cexp.const_mul (f t : ℂ)).congr_deriv (by dsimp [F']; ring))
    exact hderiv.2.differentiableAt
  have hg_sub_bd {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.re) : ‖(g z - gT T z) * cexp (T * z)‖ ≤ B / z.re := by
    have hIoi_int : IntegrableOn (fun t : ℝ ↦ (f t : ℂ) * cexp (-z * t)) (Ioi 0) volume := by
      refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul B)
        ((continuous_ofReal.comp_aestronglyMeasurable hf_meas).mul (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_real, Real.norm_eq_abs, norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
      exact mul_le_mul_of_nonneg_right (hf_bd t ht.le) (exp_pos _).le
    have hsplit : g z - gT T z = ∫ t in Ioi T, (f t : ℂ) * cexp (-z * t) := by
      rw [hg_eq z hz]
      have h1 : (∫ t in Ioi (0 : ℝ), (f t : ℂ) * cexp (-z * t)) =
          (∫ t in Ioc 0 T, (f t : ℂ) * cexp (-z * t)) + ∫ t in Ioi T, (f t : ℂ) * cexp (-z * t) := by
        rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hIoi_int.mono_set Set.Ioc_subset_Ioi_self) (hIoi_int.mono_set (Ioi_subset_Ioi hT)), Ioc_union_Ioi_eq_Ioi hT]
      rw [h1]; dsimp [gT]; rw [intervalIntegral.integral_of_le hT]; ring
    rw [hsplit, norm_mul, norm_exp, show (T * z).re = T * z.re by simp]
    have hle : ‖∫ t in Ioi T, (f t : ℂ) * cexp (-z * t)‖ ≤ ∫ t in Ioi T, B * rexp (-z.re * t) :=
      (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on (hIoi_int.mono_set (Ioi_subset_Ioi hT)).norm
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) T).const_mul B) measurableSet_Ioi fun t ht ↦ by
          rw [norm_mul, norm_real, Real.norm_eq_abs, norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
          exact mul_le_mul_of_nonneg_right (hf_bd t (hT.trans ht.le)) (exp_pos _).le
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hz) T] at hle
    calc ‖∫ t in Ioi T, (f t : ℂ) * cexp (-z * t)‖ * rexp (T * z.re)
        ≤ (B * (-rexp (-z.re * T) / -z.re)) * rexp (T * z.re) := mul_le_mul_of_nonneg_right hle (exp_pos _).le
      _ = B / z.re := by
          rw [neg_div_neg_eq, mul_div_assoc', div_mul_eq_mul_div, mul_assoc, ← Real.exp_add,
            show -z.re * T + T * z.re = 0 by ring, Real.exp_zero, mul_one]
  have hgT_bd {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z.re < 0) : ‖gT T z * cexp (T * z)‖ ≤ B / (-z.re) := by
    rw [norm_mul, norm_exp, show (T * z).re = T * z.re by simp]
    have hle : ‖gT T z‖ ≤ ∫ t in (0 : ℝ)..T, B * rexp (-z.re * t) := by
      dsimp [gT]
      refine (intervalIntegral.norm_integral_le_integral_norm hT).trans <|
        intervalIntegral.integral_mono_on hT (hf_int T hT z).norm (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ by
          rw [norm_mul, norm_real, Real.norm_eq_abs, norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
          exact mul_le_mul_of_nonneg_right (hf_bd t ht.1) (exp_pos _).le
    have heval : (∫ t in (0 : ℝ)..T, B * rexp (-z.re * t)) = B * (rexp (-z.re * T) - 1) / (-z.re) := by
      rw [intervalIntegral.integral_const_mul]
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
        (f := fun t ↦ rexp (-z.re * t) / (-z.re)) (f' := fun t ↦ rexp (-z.re * t))
        (fun t _ ↦ (((hasDerivAt_id t).const_mul (-z.re)).exp.div_const (-z.re)).congr_deriv (by dsimp only [id]; field_simp [hz.ne]))
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [h1]; simp; ring
    rw [heval] at hle
    calc ‖gT T z‖ * rexp (T * z.re)
        ≤ (B * (rexp (-z.re * T) - 1) / (-z.re)) * rexp (T * z.re) := mul_le_mul_of_nonneg_right hle (exp_pos _).le
      _ = B * (1 - rexp (T * z.re)) / (-z.re) := by
          rw [div_mul_eq_mul_div, mul_assoc, sub_mul, ← Real.exp_add, show -z.re * T + T * z.re = 0 by ring, Real.exp_zero, one_mul]
      _ ≤ B / (-z.re) := div_le_div_of_nonneg_right (by nlinarith [exp_pos (T * z.re)]) (neg_pos.mpr hz).le
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max 1 (24 * B / (π * ε) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hK_sub : ({(0 : ℝ)} ×ℂ Icc (-R) R) ⊆ U := fun z hz ↦ hUsub (by have : z.re = 0 := hz.1; change 0 ≤ z.re; linarith)
  obtain ⟨δ₀, hδ₀, hthick⟩ := (isCompact_singleton.reProdIm isCompact_Icc).exists_thickening_subset_open hUo hK_sub
  let δ : ℝ := min (δ₀ / 2) (R / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hδ₀) (half_pos hR0)
  have hδR : δ ≤ R / 2 := min_le_right _ _
  have hrect_sub : Icc (-δ) R ×ℂ Icc (-R) R ⊆ U := fun z hz ↦ by
    by_cases hzr : 0 ≤ z.re
    · exact hUsub hzr
    · refine hthick (Metric.mem_thickening_iff.mpr ⟨(z.im : ℂ) * I, ⟨by simp, by simpa using hz.2⟩, ?_⟩)
      rw [dist_eq_norm, show z - (z.im : ℂ) * I = (z.re : ℂ) by apply Complex.ext <;> simp, norm_real, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hzr)]
      linarith [hz.1.1, min_le_left (δ₀ / 2) (R / 2)]
  obtain ⟨M, hM⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn ((hg_diff.mono hrect_sub).continuousOn)
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 ⟨by simp [hδ0.le, hR0.le], by simp [hR0.le]⟩)
  have hker_hor {x y : ℝ} (hx : |x| ≤ R) (hy : |y| = R) :
      ‖(1 + ((x : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2) / ((x : ℂ) + y * I)‖ ≤ 3 * |x| / R ^ 2 := by
    have hnum : (1 : ℂ) + ((x : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2 = (x : ℂ) * ((x : ℂ) + 2 * y * I) / (R : ℂ) ^ 2 := by
      have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by exact_mod_cast (by rw [← sq_abs, hy] : y ^ 2 = R ^ 2)
      field_simp [ofReal_ne_zero.mpr hR0.ne']; ring_nf; rw [I_sq, hy2]; ring
    have hden_ge : R ≤ ‖(x : ℂ) + y * I‖ := by simpa [hy] using abs_im_le_norm ((x : ℂ) + y * I)
    have hfac_le : ‖(x : ℂ) + 2 * y * I‖ ≤ 3 * R := by
      have := norm_add_le (x : ℂ) (2 * (y : ℂ) * I)
      rw [norm_mul, norm_mul, norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hy] at this
      linarith
    rw [hnum, norm_div, norm_div, norm_mul, norm_pow, norm_real, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hR0.le]
    calc |x| * ‖(x : ℂ) + 2 * y * I‖ / R ^ 2 / ‖(x : ℂ) + y * I‖
        ≤ |x| * (3 * R) / R ^ 2 / R := by gcongr
      _ = 3 * |x| / R ^ 2 := by field_simp [hR0.ne']
  have hker_ver {x y : ℝ} (hx : |x| = R) (hy : |y| ≤ R) :
      ‖(1 + ((x : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2) / ((x : ℂ) + y * I)‖ ≤ 3 / R := by
    have hden_ge : R ≤ ‖(x : ℂ) + y * I‖ := by simpa [hx] using abs_re_le_norm ((x : ℂ) + y * I)
    have hnorm_sq : ‖(x : ℂ) + y * I‖ ^ 2 ≤ 2 * R ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, sub_zero, mul_one, add_zero, zero_add]
      nlinarith [sq_abs x, sq_abs y, hx, abs_le.mp hy]
    have hnum_le : ‖(1 : ℂ) + ((x : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 := by
      calc ‖(1 : ℂ) + ((x : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2‖
          ≤ 1 + ‖(x : ℂ) + y * I‖ ^ 2 / R ^ 2 := (norm_add_le _ _).trans_eq (by rw [norm_one, norm_div, norm_pow, norm_pow, norm_real, Real.norm_of_nonneg hR0.le])
        _ ≤ 1 + (2 * R ^ 2) / R ^ 2 := by gcongr
        _ = 3 := by field_simp [hR0.ne']; norm_num
    rw [norm_div]; exact div_le_div₀ (by norm_num) hnum_le hR0 hden_ge
  have htail_lim : Tendsto (fun T : ℝ ↦ (1 / (2 * π)) * (6 * M / (R * T) + 6 * M * R / δ * rexp (-δ * T))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ 6 * M / (R * T)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hR0)
    have h2 : Tendsto (fun T : ℝ ↦ 6 * M * R / δ * rexp (-δ * T)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ0))).const_mul (6 * M * R / δ)
    simpa using (h1.add h2).const_mul (1 / (2 * π))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((htail_lim.eventually (gt_mem_nhds (show 0 < ε / 4 by linarith))).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨T₀, fun T hT ↦ ?_⟩
  obtain ⟨hTeps, hT1⟩ := hT₀ T hT
  have hT0 : 0 < T := by linarith
  let K (z : ℂ) : ℂ := cexp (T * z) * (1 + z ^ 2 / (R : ℂ) ^ 2)
  let F1 (z : ℂ) : ℂ := (g z - gT T z) * K z / z
  let F2 (z : ℂ) : ℂ := g z * K z / z
  let F3 (z : ℂ) : ℂ := gT T z * K z / z
  have hK_diff : Differentiable ℂ K :=
    (differentiable_id.const_mul (T : ℂ)).cexp.mul ((differentiable_const 1).add ((differentiable_id.pow 2).div_const _))
  have hrect_main : rectInt F1 (-δ) R (-R) R = 2 * π * I * (g 0 - gT T 0) := by
    have h := rectInt_div_sub (a := -δ) (b := R) (c := -R) (d := R) (z₀ := 0) hUo
      (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]; exact hrect_sub)
      ((hg_diff.sub (hgT_diff T hT0.le).differentiableOn).mul hK_diff.differentiableOn)
      (by simpa using neg_lt_zero.mpr hδ0) (by simpa using hR0) (by simpa using neg_lt_zero.mpr hR0) (by simpa using hR0)
    simpa [F1, K] using h
  have hrect_left : rectInt F3 (-R) (-δ) (-R) R = 0 := by
    refine rectInt_eq_zero (((hgT_diff T hT0.le).differentiableOn.mul hK_diff.differentiableOn).div differentiableOn_id fun z hz h0 ↦ ?_)
    have hzr : z.re ≤ -δ := by rw [Set.uIcc_of_le (by linarith)] at hz; exact hz.1.2
    rw [h0, zero_re] at hzr; linarith
  have hsplit_main : 2 * π * I * (g 0 - gT T 0) =
      ((∫ x in (0 : ℝ)..R, F1 (x + (-R : ℝ) * I)) - (∫ x in (0 : ℝ)..R, F1 (x + R * I)) + I * (∫ y in (-R)..R, F1 (R + y * I))) +
      ((∫ x in (-δ)..(0 : ℝ), F2 (x + (-R : ℝ) * I)) - (∫ x in (-δ)..(0 : ℝ), F2 (x + R * I)) - I * (∫ y in (-R)..R, F2 ((-δ : ℝ) + y * I))) -
      ((∫ x in (-R)..(0 : ℝ), F3 (x + (-R : ℝ) * I)) - (∫ x in (-R)..(0 : ℝ), F3 (x + R * I)) - I * (∫ y in (-R)..R, F3 ((-R : ℝ) + y * I))) := by
    have hF1_eq (z : ℂ) : F1 z = F2 z - F3 z := by dsimp [F1, F2, F3]; ring
    have hcont2 (y : ℝ) (hy : y = -R ∨ y = R) : ContinuousOn (fun x : ℝ ↦ F2 (x + y * I)) (Icc (-δ) R) := by
      refine ((hg_diff.mono hrect_sub).continuousOn.comp (by fun_prop) fun x hx ↦
        ⟨by simpa using hx, by rcases hy with rfl | rfl <;> simp [hR0.le]⟩).mul
        (hK_diff.continuous.comp (by fun_prop)).continuousOn |>.div (by fun_prop) fun x _ h0 ↦ ?_
      have := congrArg im h0; rcases hy with rfl | rfl <;> simp at this <;> linarith
    have hcont3 (y : ℝ) (hy : y = -R ∨ y = R) : ContinuousOn (fun x : ℝ ↦ F3 (x + y * I)) (Icc (-R) R) := by
      refine (((hgT_diff T hT0.le).continuous.comp (by fun_prop)).mul (hK_diff.continuous.comp (by fun_prop))).continuousOn.div (by fun_prop) fun x _ h0 ↦ ?_
      have := congrArg im h0; rcases hy with rfl | rfl <;> simp at this <;> linarith
    have hcont2v : ContinuousOn (fun y : ℝ ↦ F2 ((-δ : ℝ) + y * I)) (Icc (-R) R) := by
      refine ((hg_diff.mono hrect_sub).continuousOn.comp (by fun_prop) fun y hy ↦
        ⟨by simp; linarith, by simpa using hy⟩).mul
        (hK_diff.continuous.comp (by fun_prop)).continuousOn |>.div (by fun_prop) fun y _ h0 ↦ ?_
      have := congrArg re h0; simp at this; linarith
    have hcont3v : ContinuousOn (fun y : ℝ ↦ F3 ((-δ : ℝ) + y * I)) (Icc (-R) R) := by
      refine (((hgT_diff T hT0.le).continuous.comp (by fun_prop)).mul (hK_diff.continuous.comp (by fun_prop))).continuousOn.div (by fun_prop) fun y _ h0 ↦ ?_
      have := congrArg re h0; simp at this; linarith
    have hsub_eq (y : ℝ) (hy : y = -R ∨ y = R) :
        (∫ x in (-δ)..R, F1 (x + y * I)) = (∫ x in (0 : ℝ)..R, F1 (x + y * I)) + (∫ x in (-δ)..(0 : ℝ), F2 (x + y * I)) - (∫ x in (-δ)..(0 : ℝ), F3 (x + y * I)) := by
      have hi1 : IntervalIntegrable (fun x : ℝ ↦ F1 (x + y * I)) volume (-δ) 0 :=
        (((hcont2 y hy).mono (Icc_subset_Icc le_rfl hR0.le)).sub ((hcont3 y hy).mono (Icc_subset_Icc (by linarith) hR0.le))).congr
          (fun x _ ↦ hF1_eq _) |>.intervalIntegrable_of_Icc (by linarith)
      have hi2 : IntervalIntegrable (fun x : ℝ ↦ F1 (x + y * I)) volume 0 R :=
        (((hcont2 y hy).mono (Icc_subset_Icc (by linarith) le_rfl)).sub ((hcont3 y hy).mono (Icc_subset_Icc (by linarith) le_rfl))).congr
          (fun x _ ↦ hF1_eq _) |>.intervalIntegrable_of_Icc hR0.le
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have h0 : (∫ x in (-δ)..(0 : ℝ), F1 (x + y * I)) = (∫ x in (-δ)..(0 : ℝ), F2 (x + y * I)) - ∫ x in (-δ)..(0 : ℝ), F3 (x + y * I) := by
        simp_rw [hF1_eq]
        exact intervalIntegral.integral_sub
          (((hcont2 y hy).mono (Icc_subset_Icc le_rfl hR0.le)).intervalIntegrable_of_Icc (by linarith))
          (((hcont3 y hy).mono (Icc_subset_Icc (by linarith) hR0.le)).intervalIntegrable_of_Icc (by linarith))
      rw [h0]; ring
    have hv_eq : (∫ y in (-R)..R, F1 ((-δ : ℝ) + y * I)) = (∫ y in (-R)..R, F2 ((-δ : ℝ) + y * I)) - ∫ y in (-R)..R, F3 ((-δ : ℝ) + y * I) := by
      simp_rw [hF1_eq]; exact intervalIntegral.integral_sub (hcont2v.intervalIntegrable_of_Icc (by linarith)) (hcont3v.intervalIntegrable_of_Icc (by linarith))
    have hjoin (y : ℝ) (hy : y = -R ∨ y = R) :
        (∫ x in (-R)..(-δ), F3 (x + y * I)) + (∫ x in (-δ)..(0 : ℝ), F3 (x + y * I)) = ∫ x in (-R)..(0 : ℝ), F3 (x + y * I) :=
      intervalIntegral.integral_add_adjacent_intervals
        (((hcont3 y hy).mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith))
        (((hcont3 y hy).mono (Icc_subset_Icc (by linarith) hR0.le)).intervalIntegrable_of_Icc (by linarith))
    unfold rectInt at hrect_main hrect_left
    rw [← hrect_main, hsub_eq (-R) (Or.inl rfl), hsub_eq R (Or.inr rfl), hv_eq]
    linear_combination hrect_left - hjoin (-R) (Or.inl rfl) + hjoin R (Or.inr rfl)
  have hR_hor (y : ℝ) (hy : |y| = R) : ‖∫ x in (0 : ℝ)..R, F1 (x + y * I)‖ ≤ 3 * B / R := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * B / R ^ 2) fun x hx ↦ ?_).trans_eq
      (by rw [sub_zero, abs_of_pos hR0]; field_simp [hR0.ne'])
    rw [uIoc_of_le hR0.le] at hx
    have h1 := hg_sub_bd hT0.le (z := (x : ℂ) + y * I) (by simp [hx.1])
    have h2 := hker_hor (by rw [abs_of_pos hx.1]; exact hx.2) hy
    rw [show F1 ((x : ℂ) + y * I) = ((g ((x : ℂ) + y * I) - gT T ((x : ℂ) + y * I)) * cexp (T * ((x : ℂ) + y * I))) *
      ((1 + ((x : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2) / ((x : ℂ) + y * I)) by dsimp [F1, K]; ring, norm_mul]
    calc ‖_‖ * ‖_‖ ≤ (B / x) * (3 * |x| / R ^ 2) := mul_le_mul (by simpa using h1) h2 (norm_nonneg _) (div_nonneg hB hx.1.le)
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos hx.1]; field_simp [hx.1.ne', hR0.ne']
  have hR_ver : ‖I * ∫ y in (-R)..R, F1 (R + y * I)‖ ≤ 6 * B / R := by
    rw [norm_mul, norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * B / R ^ 2) fun y hy ↦ ?_).trans_eq
      (by rw [show R - (-R) = 2 * R by ring, abs_of_pos (by linarith)]; field_simp [hR0.ne']; ring)
    rw [uIoc_of_le (by linarith)] at hy
    have h1 := hg_sub_bd hT0.le (z := (R : ℂ) + y * I) (by simp [hR0])
    have h2 := hker_ver (abs_of_pos hR0) (abs_le.mpr ⟨hy.1.le, hy.2⟩)
    rw [show F1 ((R : ℂ) + y * I) = ((g ((R : ℂ) + y * I) - gT T ((R : ℂ) + y * I)) * cexp (T * ((R : ℂ) + y * I))) *
      ((1 + ((R : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2) / ((R : ℂ) + y * I)) by dsimp [F1, K]; ring, norm_mul]
    calc ‖_‖ * ‖_‖ ≤ (B / R) * (3 / R) := mul_le_mul (by simpa using h1) h2 (norm_nonneg _) (div_nonneg hB hR0.le)
      _ = 3 * B / R ^ 2 := by ring
  have hL_hor (y : ℝ) (hy : |y| = R) : ‖∫ x in (-R)..(0 : ℝ), F3 (x + y * I)‖ ≤ 3 * B / R := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * B / R ^ 2) fun x hx ↦ ?_).trans_eq
      (by rw [show (0 : ℝ) - (-R) = R by ring, abs_of_pos hR0]; field_simp [hR0.ne'])
    rw [uIoc_of_le (by linarith)] at hx
    by_cases hx0 : x = 0
    · subst hx0
      have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by exact_mod_cast (by rw [← sq_abs, hy] : y ^ 2 = R ^ 2)
      have hzero : 1 + ((0 : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2 = 0 := by
        field_simp [ofReal_ne_zero.mpr hR0.ne']; ring_nf; rw [I_sq, hy2]; ring
      rw [show F3 ((0 : ℝ) + y * I) = 0 by dsimp [F3, K]; rw [hzero]; simp, norm_zero]
      exact div_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg R)
    · have hxn : x < 0 := lt_of_le_of_ne hx.2 hx0
      have h1 := hgT_bd hT0.le (z := (x : ℂ) + y * I) (by simp [hxn])
      have h2 := hker_hor (by rw [abs_of_neg hxn]; linarith [hx.1]) hy
      rw [show F3 ((x : ℂ) + y * I) = (gT T ((x : ℂ) + y * I) * cexp (T * ((x : ℂ) + y * I))) *
        ((1 + ((x : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2) / ((x : ℂ) + y * I)) by dsimp [F3, K]; ring, norm_mul]
      calc ‖_‖ * ‖_‖ ≤ (B / (-x)) * (3 * |x| / R ^ 2) := mul_le_mul (by simpa using h1) h2 (norm_nonneg _) (div_nonneg hB (neg_pos.mpr hxn).le)
        _ = 3 * B / R ^ 2 := by rw [abs_of_neg hxn]; field_simp [(neg_pos.mpr hxn).ne', hR0.ne']
  have hL_ver : ‖I * ∫ y in (-R)..R, F3 ((-R : ℝ) + y * I)‖ ≤ 6 * B / R := by
    rw [norm_mul, norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * B / R ^ 2) fun y hy ↦ ?_).trans_eq
      (by rw [show R - (-R) = 2 * R by ring, abs_of_pos (by linarith)]; field_simp [hR0.ne']; ring)
    rw [uIoc_of_le (by linarith)] at hy
    have h1 := hgT_bd hT0.le (z := ((-R : ℝ) : ℂ) + y * I) (by simp [hR0])
    have h2 := hker_ver (by rw [abs_neg, abs_of_pos hR0]) (abs_le.mpr ⟨hy.1.le, hy.2⟩)
    rw [show F3 (((-R : ℝ) : ℂ) + y * I) = (gT T (((-R : ℝ) : ℂ) + y * I) * cexp (T * (((-R : ℝ) : ℂ) + y * I))) *
      ((1 + (((-R : ℝ) : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2) / (((-R : ℝ) : ℂ) + y * I)) by dsimp [F3, K]; ring, norm_mul]
    calc ‖_‖ * ‖_‖ ≤ (B / R) * (3 / R) := mul_le_mul (by simpa using h1) h2 (norm_nonneg _) (div_nonneg hB hR0.le)
      _ = 3 * B / R ^ 2 := by ring
  have hg_hor (y : ℝ) (hy : |y| = R) : ‖∫ x in (-δ)..(0 : ℝ), F2 (x + y * I)‖ ≤ 3 * M / (R * T) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ F2 (x + y * I)) (Icc (-δ) 0) :=
      ((hg_diff.mono hrect_sub).continuousOn.comp (by fun_prop) fun x hx ↦
        ⟨⟨by simpa using hx.1, by simpa using hx.2.trans hR0.le⟩,
         by have := (abs_eq hR0.le).mp hy; rcases this with rfl | rfl <;> simp [hR0.le]⟩).mul
        (hK_diff.continuous.comp (by fun_prop)).continuousOn |>.div (by fun_prop) fun x _ h0 ↦ by
          have := congrArg im h0; simp at this; rw [this, abs_zero] at hy; linarith
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans <|
      (intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable_of_Icc (by linarith)).norm
        ((show Continuous (fun x : ℝ ↦ (3 * M / R) * rexp (T * x)) by fun_prop).intervalIntegrable _ _) fun x hx ↦ ?_).trans ?_
    · have hg_b : ‖g ((x : ℂ) + y * I)‖ ≤ M := hM _ ⟨⟨by simpa using hx.1, by simpa using hx.2.trans hR0.le⟩,
        by have := (abs_eq hR0.le).mp hy; rcases this with rfl | rfl <;> simp [hR0.le]⟩
      have hxle : |x| ≤ R := by rw [abs_of_nonpos hx.2]; linarith [hx.1]
      have hk_b : ‖(1 + ((x : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2) / ((x : ℂ) + y * I)‖ ≤ 3 / R :=
        (hker_hor hxle hy).trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxle (by norm_num)) (by positivity)).trans_eq (by field_simp [hR0.ne']))
      rw [show F2 ((x : ℂ) + y * I) = g ((x : ℂ) + y * I) * cexp (T * ((x : ℂ) + y * I)) *
        ((1 + ((x : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2) / ((x : ℂ) + y * I)) by dsimp [F2, K]; ring,
        norm_mul, norm_mul, norm_exp, show (T * ((x : ℂ) + y * I)).re = T * x by simp]
      calc ‖g ((x : ℂ) + y * I)‖ * rexp (T * x) * ‖_‖ ≤ M * rexp (T * x) * (3 / R) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hg_b (exp_pos _).le) hk_b (norm_nonneg _) (mul_nonneg hM0 (exp_pos _).le)
        _ = (3 * M / R) * rexp (T * x) := by ring
    · rw [intervalIntegral.integral_const_mul]
      have heval : (∫ x in (-δ)..(0 : ℝ), rexp (T * x)) = (1 - rexp (-(δ * T))) / T := by
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -δ) (b := 0)
          (f := fun x ↦ rexp (T * x) / T) (f' := fun x ↦ rexp (T * x))
          (fun x _ ↦ (((hasDerivAt_id x).const_mul T).exp.div_const T).congr_deriv (by dsimp only [id]; field_simp [hT0.ne']))
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        simpa [mul_neg, mul_comm T δ, sub_div] using this
      rw [heval]
      have h1 : (1 - rexp (-(δ * T))) / T ≤ 1 / T := div_le_div_of_nonneg_right (by linarith [exp_pos (-(δ * T))]) hT0.le
      calc (3 * M / R) * ((1 - rexp (-(δ * T))) / T) ≤ (3 * M / R) * (1 / T) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 3 * M / (R * T) := by ring
  have hg_ver : ‖I * ∫ y in (-R)..R, F2 ((-δ : ℝ) + y * I)‖ ≤ 6 * M * R / δ * rexp (-δ * T) := by
    rw [norm_mul, norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * M / δ * rexp (-δ * T)) fun y hy ↦ ?_).trans_eq
      (by rw [show R - (-R) = 2 * R by ring, abs_of_pos (by linarith)]; ring)
    rw [uIoc_of_le (by linarith)] at hy
    have hg_b : ‖g (((-δ : ℝ) : ℂ) + y * I)‖ ≤ M := hM _ ⟨by simp; linarith, by simp [hy.1.le, hy.2]⟩
    have hden_ge : δ ≤ ‖((-δ : ℝ) : ℂ) + y * I‖ := by simpa [abs_of_pos hδ0] using abs_re_le_norm (((-δ : ℝ) : ℂ) + y * I)
    have hnorm_sq : ‖((-δ : ℝ) : ℂ) + y * I‖ ^ 2 ≤ 2 * R ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, sub_zero, mul_one, add_zero, zero_add]
      nlinarith [hy.1, hy.2]
    have hnum_le : ‖(1 : ℂ) + (((-δ : ℝ) : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 := by
      calc ‖(1 : ℂ) + (((-δ : ℝ) : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2‖
          ≤ 1 + ‖((-δ : ℝ) : ℂ) + y * I‖ ^ 2 / R ^ 2 := (norm_add_le _ _).trans_eq (by rw [norm_one, norm_div, norm_pow, norm_pow, norm_real, Real.norm_of_nonneg hR0.le])
        _ ≤ 1 + (2 * R ^ 2) / R ^ 2 := by gcongr
        _ = 3 := by field_simp [hR0.ne']; norm_num
    rw [show F2 (((-δ : ℝ) : ℂ) + y * I) = g (((-δ : ℝ) : ℂ) + y * I) * cexp (T * (((-δ : ℝ) : ℂ) + y * I)) *
      ((1 + (((-δ : ℝ) : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2) / (((-δ : ℝ) : ℂ) + y * I)) by dsimp [F2, K]; ring,
      norm_mul, norm_mul, norm_div, norm_exp, show (T * (((-δ : ℝ) : ℂ) + y * I)).re = -δ * T by simp; ring]
    calc ‖g (((-δ : ℝ) : ℂ) + y * I)‖ * rexp (-δ * T) * (‖(1 : ℂ) + (((-δ : ℝ) : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2‖ / ‖((-δ : ℝ) : ℂ) + y * I‖)
        ≤ M * rexp (-δ * T) * (3 / δ) := mul_le_mul (mul_le_mul_of_nonneg_right hg_b (exp_pos _).le)
          (div_le_div₀ (by norm_num) hnum_le hδ0 hden_ge) (by positivity) (mul_nonneg hM0 (exp_pos _).le)
      _ = 3 * M / δ * rexp (-δ * T) := by ring
  have hnorm_tot : ‖2 * π * I * (g 0 - gT T 0)‖ ≤ 24 * B / R + 6 * M / (R * T) + 6 * M * R / δ * rexp (-δ * T) := by
    rw [hsplit_main]
    have hA : ‖(∫ x in (0 : ℝ)..R, F1 (x + (-R : ℝ) * I)) - (∫ x in (0 : ℝ)..R, F1 (x + R * I)) + I * (∫ y in (-R)..R, F1 (R + y * I))‖ ≤ 12 * B / R := by
      have h1 := hR_hor (-R) (by rw [abs_neg, abs_of_pos hR0]); have h2 := hR_hor R (abs_of_pos hR0)
      calc ‖_‖ ≤ ‖(∫ x in (0 : ℝ)..R, F1 (x + (-R : ℝ) * I)) - ∫ x in (0 : ℝ)..R, F1 (x + R * I)‖ + ‖I * ∫ y in (-R)..R, F1 (R + y * I)‖ := norm_add_le _ _
        _ ≤ (‖∫ x in (0 : ℝ)..R, F1 (x + (-R : ℝ) * I)‖ + ‖∫ x in (0 : ℝ)..R, F1 (x + R * I)‖) + ‖I * ∫ y in (-R)..R, F1 (R + y * I)‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ 12 * B / R := (add_le_add (add_le_add h1 h2) hR_ver).trans_eq (by ring)
    have hB2 : ‖(∫ x in (-δ)..(0 : ℝ), F2 (x + (-R : ℝ) * I)) - (∫ x in (-δ)..(0 : ℝ), F2 (x + R * I)) - I * (∫ y in (-R)..R, F2 ((-δ : ℝ) + y * I))‖ ≤
        6 * M / (R * T) + 6 * M * R / δ * rexp (-δ * T) := by
      have h1 := hg_hor (-R) (by rw [abs_neg, abs_of_pos hR0]); have h2 := hg_hor R (abs_of_pos hR0)
      calc ‖_‖ ≤ ‖(∫ x in (-δ)..(0 : ℝ), F2 (x + (-R : ℝ) * I)) - ∫ x in (-δ)..(0 : ℝ), F2 (x + R * I)‖ + ‖I * ∫ y in (-R)..R, F2 ((-δ : ℝ) + y * I)‖ := norm_sub_le _ _
        _ ≤ (‖∫ x in (-δ)..(0 : ℝ), F2 (x + (-R : ℝ) * I)‖ + ‖∫ x in (-δ)..(0 : ℝ), F2 (x + R * I)‖) + ‖I * ∫ y in (-R)..R, F2 ((-δ : ℝ) + y * I)‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ 6 * M / (R * T) + 6 * M * R / δ * rexp (-δ * T) := (add_le_add (add_le_add h1 h2) hg_ver).trans_eq (by ring)
    have hC : ‖(∫ x in (-R)..(0 : ℝ), F3 (x + (-R : ℝ) * I)) - (∫ x in (-R)..(0 : ℝ), F3 (x + R * I)) - I * (∫ y in (-R)..R, F3 ((-R : ℝ) + y * I))‖ ≤ 12 * B / R := by
      have h1 := hL_hor (-R) (by rw [abs_neg, abs_of_pos hR0]); have h2 := hL_hor R (abs_of_pos hR0)
      calc ‖_‖ ≤ ‖(∫ x in (-R)..(0 : ℝ), F3 (x + (-R : ℝ) * I)) - ∫ x in (-R)..(0 : ℝ), F3 (x + R * I)‖ + ‖I * ∫ y in (-R)..R, F3 ((-R : ℝ) + y * I)‖ := norm_sub_le _ _
        _ ≤ (‖∫ x in (-R)..(0 : ℝ), F3 (x + (-R : ℝ) * I)‖ + ‖∫ x in (-R)..(0 : ℝ), F3 (x + R * I)‖) + ‖I * ∫ y in (-R)..R, F3 ((-R : ℝ) + y * I)‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ 12 * B / R := (add_le_add (add_le_add h1 h2) hL_ver).trans_eq (by ring)
    have htop := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB2)) hC)
    exact htop.trans_eq (by ring)
  have h2pi_pos : 0 < 2 * π := by positivity
  rw [norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_real, Real.norm_of_nonneg pi_pos.le, norm_I, mul_one] at hnorm_tot
  rw [dist_comm, dist_eq_norm, show g 0 - ∫ t in (0 : ℝ)..T, (f t : ℂ) = g 0 - gT T 0 by dsimp [gT]; simp]
  have hBR : (24 * B / R) / (2 * π) < ε / 2 := by
    have h1 : 24 * B / (π * ε) < R := lt_of_lt_of_le (by linarith) (le_max_right 1 _)
    rw [div_lt_iff₀ h2pi_pos, div_lt_iff₀ hR0]
    have := (div_lt_iff₀ (mul_pos pi_pos hε)).mp h1; nlinarith
  have hdiv : ‖g 0 - gT T 0‖ ≤ (24 * B / R) / (2 * π) + (1 / (2 * π)) * (6 * M / (R * T) + 6 * M * R / δ * rexp (-δ * T)) :=
    ((le_div_iff₀' h2pi_pos).mpr hnorm_tot).trans_eq (by ring)
  linarith

noncomputable def zetaH (s : ℂ) : ℂ := ((s - 1) * completedRiemannZeta₀ s - (s - 1) / s + 1) / Gammaℝ s

lemma zetaH_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) : zetaH s = (s - 1) * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  rw [riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq, zetaH]
  field_simp [hs0, h1s, Gammaℝ_ne_zero_of_re_pos hs]; ring

lemma zetaH_one : zetaH 1 = 1 := by
  have hG1 : Gammaℝ 1 = 1 := by
    rw [Gammaℝ_def, Complex.Gamma_one_half_eq, ← Complex.cpow_add _ _ (ofReal_ne_zero.mpr pi_ne_zero)]
    norm_num
  simp [zetaH, hG1]

lemma differentiableOn_zetaH : DifferentiableOn ℂ zetaH {s : ℂ | 0 < s.re} := by
  intro s hs
  have hsr : 0 < s.re := hs
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hsr; exact lt_irrefl 0 hsr
  have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ (w - 1) * completedRiemannZeta₀ w - (w - 1) / w + 1) s :=
    (((differentiableAt_id.sub_const 1).mul (differentiable_completedZeta₀ s)).sub
      ((differentiableAt_id.sub_const 1).div differentiableAt_id hs0)).add_const 1
  have hG : DifferentiableAt ℂ Gammaℝ s := by
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (π : ℂ) ^ (-w / 2)) s :=
      ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl (ofReal_ne_zero.mpr pi_ne_zero)))
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) s :=
      (Complex.differentiableAt_Gamma _ fun m h ↦ by
        have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).comp s (differentiableAt_id.div_const 2)
    exact (h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ (Gammaℝ_def w).symm)
  exact (hnum.div hG (Gammaℝ_ne_zero_of_re_pos hsr)).differentiableWithinAt

lemma psi_laplace_eq {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1 : ℝ) : ℂ) * cexp (-z * t) =
      (-deriv zetaH (z + 1) / zetaH (z + 1) - 1) / (z + 1) := by
  have hz1 : 1 < (z + 1).re := by simp [hz]
  have hs_ne1 : z + 1 ≠ 1 := fun h ↦ by have := congrArg re h; simp at this; linarith
  have hs_pos : 0 < (z + 1).re := by simp; linarith
  have hH_deriv : -deriv zetaH (z + 1) / zetaH (z + 1) = -deriv riemannZeta (z + 1) / riemannZeta (z + 1) - 1 / z := by
    have hV : {w : ℂ | 0 < w.re} \ {1} ∈ 𝓝 (z + 1) :=
      ((isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton).mem_nhds ⟨hs_pos, hs_ne1⟩
    have heq : zetaH =ᶠ[𝓝 (z + 1)] fun w ↦ (w - 1) * riemannZeta w :=
      Filter.eventually_of_mem hV fun w hw ↦ zetaH_eq hw.1 hw.2
    have hζd : DifferentiableAt ℂ riemannZeta (z + 1) := differentiableAt_riemannZeta hs_ne1
    have hζ0 : riemannZeta (z + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hz1.le
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; exact lt_irrefl 0 hz
    have hhd : deriv zetaH (z + 1) = riemannZeta (z + 1) + z * deriv riemannZeta (z + 1) := by
      rw [heq.deriv_eq]
      have h := ((hasDerivAt_id (z + 1)).sub_const 1).mul hζd.hasDerivAt
      exact h.deriv.trans (by dsimp only [id]; ring)
    rw [hhd, zetaH_eq hs_pos hs_ne1, add_sub_cancel_right]
    field_simp [hz0, hζ0]; ring
  rw [hH_deriv, show (-deriv riemannZeta (z + 1) / riemannZeta (z + 1) - 1 / z - 1) / (z + 1) =
    (-deriv riemannZeta (z + 1) / riemannZeta (z + 1)) / (z + 1) - 1 / z by
      have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; exact lt_irrefl 0 hz
      have hz1ne : z + 1 ≠ 0 := fun h ↦ by have := congrArg re h; simp at this; linarith
      field_simp [hz0, hz1ne]; ring]
  let Cψ : ℝ := Real.log 4 + 4
  have hCψ0 : 0 ≤ Cψ := by dsimp [Cψ]; linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hpsi_int : IntegrableOn (fun t : ℝ ↦ (Chebyshev.psi (Real.exp t) : ℂ) * cexp (-(z + 1) * t)) (Ioi 0) volume := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (Chebyshev.psi (Real.exp t) : ℂ) * cexp (-(z + 1) * t)) (volume.restrict (Ioi 0)) :=
      (continuous_ofReal.comp_aestronglyMeasurable (Chebyshev.psi_mono.measurable.comp Real.measurable_exp).aestronglyMeasurable).mul (by fun_prop)
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul Cψ) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Chebyshev.psi_nonneg _), norm_exp,
      show (-(z + 1) * (t : ℂ)).re = -(z.re + 1) * t by simp]
    calc Chebyshev.psi (rexp t) * rexp (-(z.re + 1) * t)
        ≤ (Cψ * rexp t) * rexp (-(z.re + 1) * t) :=
          mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (exp_pos t).le) (exp_pos _).le
      _ = Cψ * rexp (-z.re * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hone_int : IntegrableOn (fun t : ℝ ↦ cexp (-z * t)) (Ioi 0) volume := by
    refine Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
  have hone_val : (∫ t in Ioi (0 : ℝ), cexp (-z * t)) = 1 / z := by
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; exact lt_irrefl 0 hz
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun t : ℝ ↦ -cexp (-z * t) / z)
      (f' := fun t : ℝ ↦ cexp (-z * t)) (a := 0) (m := 0)
      (fun t _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ -z * (u : ℂ)) (-z) t := by simpa using (hasDerivAt_id t).ofReal_comp.const_mul (-z)
        exact ((h1.cexp.neg).div_const z).congr_deriv (by field_simp [hz0]))
      hone_int
      (by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h1 : Tendsto (fun t : ℝ ↦ rexp (-z.re * t) / ‖z‖) atTop (𝓝 0) :=
          (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hz))).div_const ‖z‖ |>.trans_eq (by simp)
        refine h1.congr fun t ↦ ?_
        rw [norm_div, norm_neg, norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp])
    simpa [zero_sub, neg_div, neg_neg, one_div] using h
  have hpsi_val : (∫ t in Ioi (0 : ℝ), (Chebyshev.psi (Real.exp t) : ℂ) * cexp (-(z + 1) * t)) =
      (-deriv riemannZeta (z + 1) / riemannZeta (z + 1)) / (z + 1) := by
    rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz1]
    have hN_tend : Tendsto (fun N : ℕ ↦ ∫ t in Ioc (0 : ℝ) (Real.log (N + 1 : ℕ)), (Chebyshev.psi (Real.exp t) : ℂ) * cexp (-(z + 1) * t))
        atTop (𝓝 (∫ t in Ioi (0 : ℝ), (Chebyshev.psi (Real.exp t) : ℂ) * cexp (-(z + 1) * t))) := by
      have hlog : Tendsto (fun N : ℕ ↦ Real.log (N + 1 : ℕ)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact (intervalIntegral_tendsto_integral_Ioi 0 hpsi_int hlog).congr fun N ↦
        intervalIntegral.integral_of_le (Real.log_nonneg (show (1 : ℝ) ≤ (N + 1 : ℕ) by exact_mod_cast Nat.succ_pos N))
    have hstep (k : ℕ) (hk : 1 ≤ k) :
        (∫ t in (Real.log k)..(Real.log (k + 1 : ℕ)), (Chebyshev.psi (Real.exp t) : ℂ) * cexp (-(z + 1) * t)) =
          (Chebyshev.psi k : ℂ) * (((k : ℂ) ^ (-(z + 1)) - ((k + 1 : ℕ) : ℂ) ^ (-(z + 1))) / (z + 1)) := by
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hle : Real.log k ≤ Real.log (k + 1 : ℕ) := Real.log_le_log hkpos (by norm_cast; omega)
      have hcongr : (∫ t in (Real.log k)..(Real.log (k + 1 : ℕ)), (Chebyshev.psi (Real.exp t) : ℂ) * cexp (-(z + 1) * t)) =
          ∫ t in (Real.log k)..(Real.log (k + 1 : ℕ)), (Chebyshev.psi k : ℂ) * cexp (-(z + 1) * t) := by
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
        have hne_top : ∀ᵐ t ∂volume, t ≠ Real.log (k + 1 : ℕ) := by simp [ae_iff]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [hne_top] with t htne ht
        have ht1 : (k : ℝ) < rexp t := by rw [← Real.exp_log hkpos]; exact Real.exp_lt_exp.mpr ht.1
        have ht2 : rexp t < (k + 1 : ℕ) := by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < (k + 1 : ℕ))]
          exact Real.exp_lt_exp.mpr (lt_of_le_of_ne ht.2 htne)
        have hfl : ⌊rexp t⌋₊ = k := Nat.floor_eq_iff (exp_pos t).le |>.mpr ⟨ht1.le, by simpa using ht2⟩
        rw [Chebyshev.psi_eq_psi_coe_floor (rexp t), hfl]
      rw [hcongr, intervalIntegral.integral_const_mul]
      have hz1ne : z + 1 ≠ 0 := fun h ↦ by have := congrArg re h; simp at this; linarith
      have heval : (∫ t in (Real.log k)..(Real.log (k + 1 : ℕ)), cexp (-(z + 1) * t)) =
          ((k : ℂ) ^ (-(z + 1)) - ((k + 1 : ℕ) : ℂ) ^ (-(z + 1))) / (z + 1) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := Real.log k) (b := Real.log (k + 1 : ℕ))
          (f := fun t : ℝ ↦ -cexp (-(z + 1) * t) / (z + 1)) (f' := fun t : ℝ ↦ cexp (-(z + 1) * t))
          (fun t _ ↦ by
            have h1 : HasDerivAt (fun u : ℝ ↦ -(z + 1) * (u : ℂ)) (-(z + 1)) t := by
              simpa using (hasDerivAt_id t).ofReal_comp.const_mul (-(z + 1))
            exact ((h1.cexp.neg).div_const (z + 1)).congr_deriv (by field_simp [hz1ne]))
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        rw [h]
        have hcp (m : ℕ) (hm : 0 < m) : cexp (-(z + 1) * (Real.log m : ℂ)) = (m : ℂ) ^ (-(z + 1)) := by
          rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm.ne'), Complex.ofReal_log (Nat.cast_nonneg m), Complex.ofReal_natCast, mul_comm]
        rw [hcp k hk, hcp (k + 1) (by omega)]; ring
      rw [heval]
    have hsum_eq (N : ℕ) :
        (∫ t in Ioc (0 : ℝ) (Real.log (N + 1 : ℕ)), (Chebyshev.psi (Real.exp t) : ℂ) * cexp (-(z + 1) * t)) =
          ((∑ k ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt k : ℂ) / (k : ℂ) ^ (z + 1)) -
            (Chebyshev.psi N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-(z + 1))) / (z + 1) := by
      rw [← intervalIntegral.integral_of_le (Real.log_nonneg (by norm_cast; omega))]
      induction N with
      | zero => simp [Chebyshev.psi_zero]
      | succ N ih =>
        have hle1 : (0 : ℝ) ≤ Real.log (N + 1 : ℕ) := Real.log_nonneg (by norm_cast; omega)
        have hle2 : Real.log (N + 1 : ℕ) ≤ Real.log (N + 2 : ℕ) := Real.log_le_log (by positivity) (by norm_cast; omega)
        have hi1 : IntervalIntegrable (fun t : ℝ ↦ (Chebyshev.psi (Real.exp t) : ℂ) * cexp (-(z + 1) * t)) volume 0 (Real.log (N + 1 : ℕ)) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hle1).mpr (hpsi_int.mono_set Set.Ioc_subset_Ioi_self)
        have hi2 : IntervalIntegrable (fun t : ℝ ↦ (Chebyshev.psi (Real.exp t) : ℂ) * cexp (-(z + 1) * t)) volume (Real.log (N + 1 : ℕ)) (Real.log (N + 2 : ℕ)) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hle2).mpr (hpsi_int.mono_set fun t ht ↦ lt_of_le_of_lt hle1 ht.1)
        rw [show (N + 1 + 1 : ℕ) = N + 2 by omega, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
          ih, hstep (N + 1) (by omega), sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
        have hpsi_succ : Chebyshev.psi (N + 1 : ℕ) = Chebyshev.psi N + ArithmeticFunction.vonMangoldt (N + 1) := by
          rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast]
          exact sum_Icc_succ_top (by omega : 0 ≤ N + 1) _
        have hpsi_succC : (Chebyshev.psi (N + 1 : ℕ) : ℂ) = (Chebyshev.psi N : ℂ) + (ArithmeticFunction.vonMangoldt (N + 1) : ℂ) := by exact_mod_cast hpsi_succ
        rw [hpsi_succC, cpow_neg, div_eq_mul_inv]; ring
    have hL_tend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt k : ℂ) / (k : ℂ) ^ (z + 1))
        atTop (𝓝 (LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (z + 1))) := by
      have h1 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hz1).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun N ↦ ?_
      change ∑ k ∈ range (N + 1), LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (z + 1) k = _
      rw [sum_range_eq_add_Ico _ (by omega : 0 < N + 1)]
      simp only [LSeries.term_zero, zero_add]
      refine sum_congr (by ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega) fun k hk ↦ ?_
      rw [LSeries.term_of_ne_zero (by have := (mem_Ico.mp hk).1; omega)]
    have hrem_tend : Tendsto (fun N : ℕ ↦ (Chebyshev.psi N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-(z + 1))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun N : ℕ ↦ Cψ / ((N + 1 : ℕ) : ℝ) ^ z.re) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hz).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) h0
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Chebyshev.psi_nonneg _), ← Complex.ofReal_natCast,
        norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < (N + 1 : ℕ)),
        show (-(z + 1)).re = -(z.re + 1) by simp, rpow_neg (by positivity), rpow_add_one (by positivity : ((N + 1 : ℕ) : ℝ) ≠ 0)]
      have hpsi_le : Chebyshev.psi N ≤ Cψ * (N + 1 : ℕ) :=
        (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)).trans (mul_le_mul_of_nonneg_left (by norm_cast; omega) hCψ0)
      calc Chebyshev.psi N * (((N + 1 : ℕ) : ℝ) ^ z.re * ((N + 1 : ℕ) : ℝ))⁻¹
          ≤ (Cψ * (N + 1 : ℕ)) * (((N + 1 : ℕ) : ℝ) ^ z.re * ((N + 1 : ℕ) : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hpsi_le (by positivity)
        _ = Cψ / ((N + 1 : ℕ) : ℝ) ^ z.re := by
            have hp : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hrp : ((N + 1 : ℕ) : ℝ) ^ z.re ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
            field_simp [hp, hrp]
    have hRHS_tend : Tendsto (fun N : ℕ ↦ ((∑ k ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt k : ℂ) / (k : ℂ) ^ (z + 1)) -
          (Chebyshev.psi N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-(z + 1))) / (z + 1))
        atTop (𝓝 (LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (z + 1) / (z + 1))) := by
      simpa using (hL_tend.sub hrem_tend).div_const (z + 1)
    exact tendsto_nhds_unique hN_tend (hRHS_tend.congr fun N ↦ (hsum_eq N).symm)
  have hfn_eq : ∀ t : ℝ, ((Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1 : ℝ) : ℂ) * cexp (-z * t) =
      (Chebyshev.psi (Real.exp t) : ℂ) * cexp (-(z + 1) * t) - cexp (-z * t) := fun t ↦ by
    push_cast; rw [sub_mul, one_mul, mul_comm (cexp (-(t : ℂ))), mul_assoc, ← Complex.exp_add]; congr 3; ring
  simp_rw [hfn_eq]
  rw [integral_sub hpsi_int hone_int, hpsi_val, hone_val]

theorem tendsto_psi_div : Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1) := by
  let Cψ : ℝ := Real.log 4 + 4
  have hCψ0 : 0 ≤ Cψ := by dsimp [Cψ]; linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  let f : ℝ → ℝ := fun t ↦ rexp (-t) * Chebyshev.psi (rexp t) - 1
  let U : Set ℂ := {z : ℂ | -1 < z.re} ∩ {z : ℂ | zetaH (z + 1) ≠ 0}
  have hUo : IsOpen U := by
    have h1 : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const continuous_re
    have hcont : ContinuousOn (fun z : ℂ ↦ zetaH (z + 1)) {z : ℂ | -1 < z.re} :=
      differentiableOn_zetaH.continuousOn.comp (continuous_id.add continuous_const).continuousOn fun z hz ↦ by
        change 0 < (z + 1).re; simp; linarith [show -1 < z.re from hz]
    exact hcont.isOpen_inter_preimage h1 isOpen_compl_singleton
  have hUsub : {z : ℂ | 0 ≤ z.re} ⊆ U := fun z hz ↦ by
    refine ⟨by change -1 < z.re; linarith [show 0 ≤ z.re from hz], ?_⟩
    change zetaH (z + 1) ≠ 0
    by_cases hz0 : z = 0
    · rw [hz0, zero_add, zetaH_one]; exact one_ne_zero
    · rw [zetaH_eq (by simp; linarith [show 0 ≤ z.re from hz]) (by simpa using hz0), add_sub_cancel_right]
      exact mul_ne_zero hz0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith [show 0 ≤ z.re from hz]))
  let g : ℂ → ℂ := fun z ↦ (-deriv zetaH (z + 1) / zetaH (z + 1) - 1) / (z + 1)
  have hg_diff : DifferentiableOn ℂ g U := fun z hz ↦ by
    have hz1 : 0 < (z + 1).re := by simp; linarith [show -1 < z.re from hz.1]
    have hO : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
    have hHd : DifferentiableAt ℂ zetaH (z + 1) := differentiableOn_zetaH.differentiableAt (hO.mem_nhds hz1)
    have hHdd : DifferentiableAt ℂ (deriv zetaH) (z + 1) :=
      ((differentiableOn_zetaH.analyticOnNhd hO).deriv).differentiableOn.differentiableAt (hO.mem_nhds hz1)
    have hadd : DifferentiableAt ℂ (fun w : ℂ ↦ w + 1) z := differentiableAt_id.add_const 1
    have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ -deriv zetaH (w + 1) / zetaH (w + 1) - 1) z :=
      (((hHdd.neg).div hHd hz.2).sub_const 1).comp z hadd
    exact (hnum.div hadd (fun h ↦ by rw [h, zero_re] at hz1; exact lt_irrefl 0 hz1)).differentiableWithinAt
  have hf_bd (t : ℝ) : |f t| ≤ Cψ + 1 := by
    dsimp [f]
    have h1 : 0 ≤ rexp (-t) * Chebyshev.psi (rexp t) := mul_nonneg (exp_pos _).le (Chebyshev.psi_nonneg _)
    have h2 : rexp (-t) * Chebyshev.psi (rexp t) ≤ Cψ := by
      calc rexp (-t) * Chebyshev.psi (rexp t) ≤ rexp (-t) * (Cψ * rexp t) :=
            mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (exp_pos t).le) (exp_pos _).le
        _ = Cψ := by rw [mul_comm Cψ, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [abs_le]; constructor <;> linarith
  have hconv : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (f t : ℂ)) atTop (𝓝 (g 0)) :=
    newman_rect (B := Cψ + 1) (by linarith)
      (((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
        (Chebyshev.psi_mono.measurable.comp Real.measurable_exp).aestronglyMeasurable).sub aestronglyMeasurable_const)
      (fun t _ ↦ hf_bd t) hUo hUsub hg_diff fun z hz ↦ (psi_laplace_eq hz).symm
  have hconvR : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (g 0).re) := by
    have := (continuous_re.tendsto (g 0)).comp hconv
    refine this.congr fun T ↦ ?_
    change ((∫ t in (0 : ℝ)..T, (f t : ℂ)).re) = _; rw [intervalIntegral.integral_ofReal, ofReal_re]
  have hf_int (a b : ℝ) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hmeas : AEStronglyMeasurable f (volume.restrict (Ioc a b)) :=
      ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
        (Chebyshev.psi_mono.measurable.comp Real.measurable_exp).aestronglyMeasurable).sub aestronglyMeasurable_const
    refine Integrable.mono' (integrableOn_const (C := Cψ + 1) (hs := measure_Ioc_lt_top.ne)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _; rw [Real.norm_eq_abs]; exact hf_bd t
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  have hδeps : δ ≤ ε / 2 := min_le_left _ _
  let c : ℝ := min (δ - Real.log (1 + δ)) (Real.log (1 / (1 - δ)) - δ)
  have hc0 : 0 < c := lt_min
    (by linarith [Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + δ) (by linarith : (1 + δ : ℝ) ≠ 1)])
    (by have := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 - δ) (by linarith : (1 - δ : ℝ) ≠ 1); rw [one_div, Real.log_inv]; linarith)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hconvR (c / 3) (by linarith)
  refine ⟨rexp (max T₀ 0 + Real.log (1 / (1 - δ)) + 1), fun x hx ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (1 / (1 - δ)) := log_nonneg (by rw [one_le_div (by linarith)]; linarith)
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by linarith [le_max_right T₀ 0])).trans_le hx
  have hlogx : max T₀ 0 + Real.log (1 / (1 - δ)) + 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr hx
  have hdiff {a b : ℝ} (haT : T₀ ≤ a) (ha0 : 0 ≤ a) (hab : a ≤ b) : |∫ t in a..b, f t| < 2 * c / 3 := by
    have h1 := hT₀ a haT; have h2 := hT₀ b (haT.trans hab)
    rw [Real.dist_eq] at h1 h2
    have hsub : (∫ t in a..b, f t) = (∫ t in (0 : ℝ)..b, f t) - ∫ t in (0 : ℝ)..a, f t := by
      linarith [intervalIntegral.integral_add_adjacent_intervals (hf_int 0 a ha0) (hf_int a b hab)]
    rw [hsub]; have := abs_sub_le (∫ t in (0 : ℝ)..b, f t) (g 0).re (∫ t in (0 : ℝ)..a, f t)
    rw [abs_sub_comm (g 0).re] at this; linarith
  have hup : Chebyshev.psi x / x ≤ 1 + δ := by
    by_contra hgt; push Not at hgt
    have hpsi : (1 + δ) * x < Chebyshev.psi x := (lt_div_iff₀ (by linarith)).mp hgt
    let a := Real.log x; let b := Real.log ((1 + δ) * x)
    have ha0 : 0 ≤ a := log_nonneg hx1.le
    have h1px : 0 < (1 + δ) * x := by nlinarith
    have hab : a ≤ b := Real.log_le_log (by linarith) (by nlinarith)
    have hlow : δ - Real.log (1 + δ) ≤ ∫ t in a..b, f t := by
      have hge : ∀ t ∈ Icc a b, (1 + δ) * x * rexp (-t) - 1 ≤ f t := fun t ht ↦ by
        dsimp [f]
        have hxt : x ≤ rexp t := by rw [← Real.exp_log (by linarith : 0 < x)]; exact Real.exp_le_exp.mpr ht.1
        have hpm := Chebyshev.psi_mono hxt
        nlinarith [exp_pos (-t)]
      refine le_trans ?_ (intervalIntegral.integral_mono_on hab (Continuous.intervalIntegrable (by fun_prop) _ _) (hf_int a b hab) hge)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
        (f := fun t ↦ -((1 + δ) * x * rexp (-t)) - t) (f' := fun t ↦ (1 + δ) * x * rexp (-t) - 1)
        (fun t _ ↦ ((((by simpa using (hasDerivAt_id t).neg.exp : HasDerivAt (fun u : ℝ ↦ rexp (-u)) (-rexp (-t)) t).const_mul
          ((1 + δ) * x)).neg).sub (hasDerivAt_id t)).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [h, Real.exp_neg, Real.exp_neg]; dsimp [a, b]
      rw [Real.exp_log h1px, Real.exp_log (by linarith : 0 < x), Real.log_mul (by linarith) (by linarith)]
      have : -((1 + δ) * x * ((1 + δ) * x)⁻¹) - (Real.log (1 + δ) + Real.log x) - (-((1 + δ) * x * x⁻¹) - Real.log x) = δ - Real.log (1 + δ) := by
        field_simp [(by linarith : (0 : ℝ) < x).ne', (by linarith : (0 : ℝ) < 1 + δ).ne']; ring
      linarith
    have := hdiff (by linarith [le_max_left T₀ 0]) ha0 hab
    linarith [min_le_left (δ - Real.log (1 + δ)) (Real.log (1 / (1 - δ)) - δ), le_abs_self (∫ t in a..b, f t)]
  have hlo : 1 - δ ≤ Chebyshev.psi x / x := by
    by_contra hlt; push Not at hlt
    have hpsi : Chebyshev.psi x < (1 - δ) * x := (div_lt_iff₀ (by linarith)).mp hlt
    let a := Real.log ((1 - δ) * x); let b := Real.log x
    have h1mx : 0 < (1 - δ) * x := by nlinarith
    have ha_eq : a = Real.log x - Real.log (1 / (1 - δ)) := by
      dsimp [a]; rw [Real.log_mul (by linarith) (by linarith), one_div, Real.log_inv]; ring
    have ha0 : 0 ≤ a := by linarith [le_max_right T₀ 0]
    have hab : a ≤ b := Real.log_le_log h1mx (by nlinarith)
    have hupp : ∫ t in a..b, f t ≤ -(Real.log (1 / (1 - δ)) - δ) := by
      have hle : ∀ t ∈ Icc a b, f t ≤ (1 - δ) * x * rexp (-t) - 1 := fun t ht ↦ by
        dsimp [f]
        have htx : rexp t ≤ x := by rw [← Real.exp_log (by linarith : 0 < x)]; exact Real.exp_le_exp.mpr ht.2
        have hpm := Chebyshev.psi_mono htx
        nlinarith [exp_pos (-t)]
      refine (intervalIntegral.integral_mono_on hab (hf_int a b hab) (Continuous.intervalIntegrable (by fun_prop) _ _) hle).trans ?_
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
        (f := fun t ↦ -((1 - δ) * x * rexp (-t)) - t) (f' := fun t ↦ (1 - δ) * x * rexp (-t) - 1)
        (fun t _ ↦ ((((by simpa using (hasDerivAt_id t).neg.exp : HasDerivAt (fun u : ℝ ↦ rexp (-u)) (-rexp (-t)) t).const_mul
          ((1 - δ) * x)).neg).sub (hasDerivAt_id t)).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [h, Real.exp_neg, Real.exp_neg]; dsimp [a, b]
      rw [Real.exp_log (by linarith), Real.exp_log h1mx, Real.log_mul (by linarith) (by linarith), one_div, Real.log_inv]
      have : -((1 - δ) * x * x⁻¹) - Real.log x - (-((1 - δ) * x * ((1 - δ) * x)⁻¹) - (Real.log (1 - δ) + Real.log x)) = -(-Real.log (1 - δ) - δ) := by
        field_simp [(by linarith : (0 : ℝ) < x).ne', (by linarith : (0 : ℝ) < 1 - δ).ne']; ring
      linarith
    have := hdiff (by linarith [le_max_left T₀ 0]) ha0 hab
    linarith [min_le_right (δ - Real.log (1 + δ)) (Real.log (1 / (1 - δ)) - δ), neg_le_abs (∫ t in a..b, f t)]
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

theorem tendsto_theta_div : Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) := by
  have hlog_sq : Tendsto (fun x : ℝ ↦ 2 * Real.log x / √x) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero.const_mul 2
    refine (by simpa using h1 : Tendsto (fun x : ℝ ↦ 2 * (Real.log x / x ^ (1 / 2 : ℝ))) atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; rw [Real.sqrt_eq_rpow]; ring
  have hlo : Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x - 2 * Real.log x / √x) atTop (𝓝 1) := by simpa using tendsto_psi_div.sub hlog_sq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_psi_div ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hdiff := (abs_le.mp (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx)).2
    have hdiv : 2 * √x * Real.log x / x = 2 * Real.log x / √x := by
      rw [div_eq_div_iff (by linarith) (Real.sqrt_pos.mpr (by linarith)).ne']
      calc 2 * √x * Real.log x * √x = 2 * Real.log x * (√x * √x) := by ring
        _ = 2 * Real.log x * x := by rw [Real.mul_self_sqrt (by linarith)]
    rw [← hdiv, ← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_le_div_of_nonneg_right (Chebyshev.theta_le_psi x) hx.le

end Sec1

namespace Sec2

open scoped BigOperators
open Finset Filter Topology

noncomputable def phi0 (x y : ℝ) : ℤ :=
  3 * (⌊y⌋ - ⌊(27 : ℝ) * x⌋ - ⌊y - (27 : ℝ) * x⌋) +
  3 * (⌊(91 : ℝ) * x - y⌋ - ⌊(27 : ℝ) * x⌋ - ⌊(64 : ℝ) * x - y⌋) +
  ∑ u ∈ Icc (1 : ℕ) 10,
    (⌊((35 - 2 * u : ℕ) : ℝ) * x⌋ - ⌊y - ((28 + u : ℕ) : ℝ) * x⌋ - ⌊((63 - u : ℕ) : ℝ) * x - y⌋)

lemma phi0_add_int (x y : ℝ) (k m : ℤ) : phi0 (x + k) (y + m) = phi0 x y := by
  have h1 (a : ℝ) (c : ℤ) : ⌊a + (c : ℝ)⌋ = ⌊a⌋ + c := Int.floor_add_intCast a c
  unfold phi0
  have ha : ⌊(27 : ℝ) * (x + k)⌋ = ⌊(27 : ℝ) * x⌋ + 27 * k := by
    rw [show (27 : ℝ) * (x + k) = 27 * x + ((27 * k : ℤ) : ℝ) by push_cast; ring, h1]
  have hb : ⌊y + m - (27 : ℝ) * (x + k)⌋ = ⌊y - (27 : ℝ) * x⌋ + (m - 27 * k) := by
    rw [show y + m - (27 : ℝ) * (x + k) = (y - 27 * x) + ((m - 27 * k : ℤ) : ℝ) by push_cast; ring, h1]
  have hc : ⌊(91 : ℝ) * (x + k) - (y + m)⌋ = ⌊(91 : ℝ) * x - y⌋ + (91 * k - m) := by
    rw [show (91 : ℝ) * (x + k) - (y + m) = (91 * x - y) + ((91 * k - m : ℤ) : ℝ) by push_cast; ring, h1]
  have hd : ⌊(64 : ℝ) * (x + k) - (y + m)⌋ = ⌊(64 : ℝ) * x - y⌋ + (64 * k - m) := by
    rw [show (64 : ℝ) * (x + k) - (y + m) = (64 * x - y) + ((64 * k - m : ℤ) : ℝ) by push_cast; ring, h1]
  have hsum : ∑ u ∈ Icc (1 : ℕ) 10, (⌊((35 - 2 * u : ℕ) : ℝ) * (x + k)⌋ -
      ⌊y + m - ((28 + u : ℕ) : ℝ) * (x + k)⌋ - ⌊((63 - u : ℕ) : ℝ) * (x + k) - (y + m)⌋) =
      ∑ u ∈ Icc (1 : ℕ) 10, (⌊((35 - 2 * u : ℕ) : ℝ) * x⌋ -
      ⌊y - ((28 + u : ℕ) : ℝ) * x⌋ - ⌊((63 - u : ℕ) : ℝ) * x - y⌋) := by
    refine sum_congr rfl fun u hu ↦ ?_
    have hu10 : u ≤ 10 := (mem_Icc.mp hu).2
    have h1u : ⌊((35 - 2 * u : ℕ) : ℝ) * (x + k)⌋ = ⌊((35 - 2 * u : ℕ) : ℝ) * x⌋ + ((35 - 2 * u : ℕ) : ℤ) * k := by
      rw [show ((35 - 2 * u : ℕ) : ℝ) * (x + k) = ((35 - 2 * u : ℕ) : ℝ) * x + ((((35 - 2 * u : ℕ) : ℤ) * k : ℤ) : ℝ) by push_cast; ring, h1]
    have h2u : ⌊y + m - ((28 + u : ℕ) : ℝ) * (x + k)⌋ = ⌊y - ((28 + u : ℕ) : ℝ) * x⌋ + (m - ((28 + u : ℕ) : ℤ) * k) := by
      rw [show y + m - ((28 + u : ℕ) : ℝ) * (x + k) = (y - ((28 + u : ℕ) : ℝ) * x) + ((m - ((28 + u : ℕ) : ℤ) * k : ℤ) : ℝ) by push_cast; ring, h1]
    have h3u : ⌊((63 - u : ℕ) : ℝ) * (x + k) - (y + m)⌋ = ⌊((63 - u : ℕ) : ℝ) * x - y⌋ + (((63 - u : ℕ) : ℤ) * k - m) := by
      rw [show ((63 - u : ℕ) : ℝ) * (x + k) - (y + m) = (((63 - u : ℕ) : ℝ) * x - y) + ((((63 - u : ℕ) : ℤ) * k - m : ℤ) : ℝ) by push_cast; ring, h1]
    rw [h1u, h2u, h3u]
    have h0 : ((35 - 2 * u : ℕ) : ℤ) + ((28 + u : ℕ) : ℤ) - ((63 - u : ℕ) : ℤ) = 0 := by omega
    linear_combination k * h0
  rw [h1 y m, ha, hb, hc, hd, hsum]; ring

def wtL (m : ℕ) : ℕ := if m = 27 then 3 else if 29 ≤ m ∧ m ≤ 38 then 1 else 0
def wtP (m : ℕ) : ℕ := if m = 64 then 3 else if 53 ≤ m ∧ m ≤ 62 then 1 else 0
def wtN (m : ℕ) : ℕ := if m = 91 then 3 else 0
def all23 : List ℕ := [27,29,30,31,32,33,34,35,36,37,38,53,54,55,56,57,58,59,60,61,62,64,91]
def z81 : List ℕ := [15,17,19,21,23,25,27,29,30,31,32,33,34,35,36,37,38,53,54,55,56,57,58,59,60,61,62,64,91]

noncomputable def phiC (x : ℝ) : ℤ :=
  3 * (⌊(91 : ℝ) * x⌋ - ⌊(27 : ℝ) * x⌋ - ⌊(64 : ℝ) * x⌋) +
  ∑ u ∈ Icc (1 : ℕ) 10, (⌊((35 - 2 * u : ℕ) : ℝ) * x⌋ + ⌊((28 + u : ℕ) : ℝ) * x⌋ - ⌊((63 - u : ℕ) : ℝ) * x⌋)

noncomputable def phiW (x y : ℝ) : ℤ :=
  (all23.map fun (m : ℕ) ↦ (if y < Int.fract ((m : ℝ) * x) then (wtL m : ℤ) else 0) +
    (if Int.fract ((m : ℝ) * x) < y then (wtP m : ℤ) - (wtN m : ℤ) else 0)).sum

lemma phi0_eq_phiC_add_phiW {x y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    phi0 x y = phiC x + phiW x y := by
  have hyf : ⌊y⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hy0, by simpa using hy1⟩
  have hL (a : ℝ) : ⌊y - a⌋ = -⌊a⌋ - if y < Int.fract a then 1 else 0 := by
    have h1 : y - a = (y - Int.fract a) + ((-⌊a⌋ : ℤ) : ℝ) := by push_cast; linarith [Int.floor_add_fract a]
    rw [h1, Int.floor_add_intCast]
    split_ifs with hlt
    · have : ⌊y - Int.fract a⌋ = -1 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith [Int.fract_lt_one a]
      omega
    · have : ⌊y - Int.fract a⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith [Int.fract_nonneg a]
      omega
  have hR (a : ℝ) : ⌊a - y⌋ = ⌊a⌋ - if Int.fract a < y then 1 else 0 := by
    have h1 : a - y = (Int.fract a - y) + ((⌊a⌋ : ℤ) : ℝ) := by linarith [Int.floor_add_fract a]
    rw [h1, Int.floor_add_intCast]
    split_ifs with hlt
    · have : ⌊Int.fract a - y⌋ = -1 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith [Int.fract_nonneg a]
      omega
    · have : ⌊Int.fract a - y⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith [Int.fract_lt_one a]
      omega
  unfold phi0 phiC phiW
  rw [hyf, hL, hR, hR]
  have hsum : ∑ u ∈ Icc (1 : ℕ) 10, (⌊((35 - 2 * u : ℕ) : ℝ) * x⌋ - ⌊y - ((28 + u : ℕ) : ℝ) * x⌋ - ⌊((63 - u : ℕ) : ℝ) * x - y⌋) =
      (∑ u ∈ Icc (1 : ℕ) 10, (⌊((35 - 2 * u : ℕ) : ℝ) * x⌋ + ⌊((28 + u : ℕ) : ℝ) * x⌋ - ⌊((63 - u : ℕ) : ℝ) * x⌋)) +
      (∑ u ∈ Icc (1 : ℕ) 10, (if y < Int.fract (((28 + u : ℕ) : ℝ) * x) then (1 : ℤ) else 0)) +
      (∑ u ∈ Icc (1 : ℕ) 10, (if Int.fract (((63 - u : ℕ) : ℝ) * x) < y then (1 : ℤ) else 0)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [hL, hR]; split_ifs <;> ring
  have hsum10 (f : ℕ → ℤ) : ∑ u ∈ Icc (1 : ℕ) 10, f u =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
    rw [show Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
    simp; ring
  have hif (p : Prop) [Decidable p] (c : ℤ) : (if p then c else 0) = c * (if p then 1 else 0) := by
    split_ifs <;> ring
  rw [hsum, hsum10, hsum10, hsum10]
  simp only [all23, wtL, wtP, wtN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
  rw [hif _ 3, hif _ 3, hif _ (-3)]
  ring

def mergeRat : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | n + 1, x :: xs, y :: ys =>
    let lhs := x.1 * y.2; let rhs := y.1 * x.2
    if Nat.blt lhs rhs then x :: mergeRat n xs (y :: ys)
    else if Nat.beq lhs rhs then x :: mergeRat n xs ys
    else y :: mergeRat n (x :: xs) ys

def msortRat : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs => xs
  | _, [] => []
  | _, [x] => [x]
  | n + 1, xs =>
    let k := xs.length / 2
    mergeRat (xs.length + 1) (msortRat n (xs.take k)) (msortRat n (xs.drop k))

def rawBps : List (ℕ × ℕ) :=
  let base := z81.flatMap fun m ↦ (List.range m).filterMap fun k ↦
    if Nat.blt m (33 * k) then some (k, m) else none
  msortRat 12 ((1, 33) :: (1, 1) :: base)

def insMid (p1 q1 p2 q2 m : ℕ) : List ℕ → List ℕ
  | [] => [m]
  | y :: ys =>
    let cm := m * p1 / q1; let cy := y * p1 / q1
    let a1 := m * p1 + cy * q1; let a2 := y * p1 + cm * q1
    let b1 := m * p2 + cy * q2; let b2 := y * p2 + cm * q2
    if Nat.ble (a1 * q2 + b1 * q1) (a2 * q2 + b2 * q1) then m :: y :: ys else y :: insMid p1 q1 p2 q2 m ys

def sortMid (p1 q1 p2 q2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | m :: ms => insMid p1 q1 p2 q2 m (sortMid p1 q1 p2 q2 ms)

def ordOkPair (p1 q1 p2 q2 m1 m2 : ℕ) : Bool :=
  let c1 := m1 * p1 / q1; let c2 := m2 * p1 / q1
  let a1 := m1 * p1 + c2 * q1; let a2 := m2 * p1 + c1 * q1
  let b1 := m1 * p2 + c2 * q2; let b2 := m2 * p2 + c1 * q2
  Nat.ble a1 a2 && Nat.ble b1 b2 && (Nat.blt a1 a2 || Nat.blt b1 b2)

def checkOrd (p1 q1 p2 q2 : ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | m1 :: m2 :: ms => ordOkPair p1 q1 p2 q2 m1 m2 && checkOrd p1 q1 p2 q2 (m2 :: ms)

def segPos (p1 q1 : ℕ) : ℕ :=
  let c (m : ℕ) := m * p1 / q1
  3 * c 91 + c 33 + c 29 + c 31 + c 30 + c 29 + c 31 + c 27 + c 32 + c 25 + c 33 +
    c 23 + c 34 + c 21 + c 35 + c 19 + c 36 + c 17 + c 37 + c 15 + c 38

def segNeg (p1 q1 : ℕ) : ℕ :=
  let c (m : ℕ) := m * p1 / q1
  3 * c 27 + 3 * c 64 + c 62 + c 61 + c 60 + c 59 + c 58 + c 57 + c 56 + c 55 + c 54 + c 53

def minNat (pos neg accL best : ℕ) : List ℕ → ℕ
  | [] => Nat.min best (pos + accL - neg)
  | m :: ms =>
    let accL' := accL - wtL m
    minNat (pos + wtP m) (neg + wtN m) accL' (Nat.min best (Nat.min (pos + accL - neg) (pos + accL' - neg))) ms

def findCross (p1 q1 p2 q2 : ℕ) : List ℕ → Option (ℕ × ℕ)
  | [] => none
  | [_] => none
  | m1 :: m2 :: ms =>
    if ordOkPair p1 q1 p2 q2 m1 m2 then findCross p1 q1 p2 q2 (m2 :: ms)
    else
      let c1 := m1 * p1 / q1; let c2 := m2 * p1 / q1
      if Nat.blt m1 m2 then some (c2 - c1, m2 - m1) else some (c1 - c2, m1 - m2)

structure Seg where
  p1 : ℕ
  q1 : ℕ
  p2 : ℕ
  q2 : ℕ
  v : ℕ
  ord : List ℕ

def evalSeg : ℕ → ℕ × ℕ → ℕ × ℕ → List Seg
  | 0, _, _ => []
  | fuel + 1, a, b =>
    let (p1, q1) := a; let (p2, q2) := b
    let ord := sortMid p1 q1 p2 q2 all23
    match findCross p1 q1 p2 q2 ord with
    | none =>
      let v := minNat (segPos p1 q1) (segNeg p1 q1) 13 999 ord
      if Nat.blt 0 v then [⟨p1, q1, p2, q2, v, ord⟩] else []
    | some c => evalSeg fuel a c ++ evalSeg fuel c b

def genCert : List Seg := (rawBps.zip rawBps.tail).flatMap fun (a, b) ↦ evalSeg 6 a b

def checkMin (v pos neg accL : ℕ) : List ℕ → Bool
  | [] => Nat.ble (v + neg) (pos + accL)
  | m :: ms =>
    let accL' := accL - wtL m
    Nat.ble (v + neg) (pos + accL) && Nat.ble (v + neg) (pos + accL') &&
      checkMin v (pos + wtP m) (neg + wtN m) accL' ms

def checkSeg (s : Seg) : Bool :=
  Nat.blt 0 s.q1 && Nat.blt 0 s.q2 && Nat.blt (s.p1 * s.q2) (s.p2 * s.q1) &&
  Nat.ble s.q1 (33 * s.p1) && Nat.ble s.p2 s.q2 &&
  z81.all (fun m ↦ Nat.ble (m * s.p2) (((m * s.p1) / s.q1 + 1) * s.q2)) &&
  checkOrd s.p1 s.q1 s.p2 s.q2 s.ord && checkMin s.v (segPos s.p1 s.q1) (segNeg s.p1 s.q1) 13 s.ord

def checkDisj : List Seg → Bool
  | [] => true
  | [_] => true
  | a :: b :: rs => Nat.ble (a.p2 * b.q1) (b.p1 * a.q2) && checkDisj (b :: rs)

def score10 (s : Seg) : ℕ :=
  (List.range 10).foldl (fun acc k ↦
    acc + (100000 * s.v * (s.p2 * s.q1 - s.p1 * s.q2)) / ((k * s.q1 + s.p1) * (k * s.q2 + s.p2))) 0

theorem cert_valid :
    genCert.all checkSeg = true ∧ checkDisj genCert = true ∧ 17610000 ≤ (genCert.map score10).sum := by
  decide +kernel

lemma insMid_perm (p1 q1 p2 q2 m : ℕ) : ∀ L : List ℕ, (insMid p1 q1 p2 q2 m L).Perm (m :: L)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insMid; dsimp only; split_ifs
    · exact List.Perm.refl _
    · exact ((insMid_perm p1 q1 p2 q2 m ys).cons y).trans (List.Perm.swap m y ys)

lemma sortMid_perm (p1 q1 p2 q2 : ℕ) : ∀ L : List ℕ, (sortMid p1 q1 p2 q2 L).Perm L
  | [] => List.Perm.refl _
  | m :: ms => (insMid_perm p1 q1 p2 q2 m _).trans ((sortMid_perm p1 q1 p2 q2 ms).cons m)

lemma evalSeg_perm : ∀ (fuel : ℕ) (a b : ℕ × ℕ) (s : Seg), s ∈ evalSeg fuel a b → s.ord.Perm all23
  | 0, _, _, _, h => by cases h
  | fuel + 1, (p1, q1), (p2, q2), s, h => by
    unfold evalSeg at h; dsimp only at h
    have hord : (sortMid p1 q1 p2 q2 all23).Perm all23 := sortMid_perm p1 q1 p2 q2 all23
    generalize sortMid p1 q1 p2 q2 all23 = ord at h hord
    cases hf : findCross p1 q1 p2 q2 ord with
    | none =>
      rw [hf] at h; dsimp only at h
      split_ifs at h
      · rw [List.mem_singleton] at h; rw [h]; exact hord
      · cases h
    | some c =>
      rw [hf] at h; dsimp only at h
      rw [List.mem_append] at h
      rcases h with h | h
      · exact evalSeg_perm fuel _ _ s h
      · exact evalSeg_perm fuel _ _ s h

lemma genCert_perm {s : Seg} (hs : s ∈ genCert) : s.ord.Perm all23 := by
  unfold genCert at hs; rw [List.mem_flatMap] at hs
  obtain ⟨⟨a, b⟩, _, hs⟩ := hs; exact evalSeg_perm 6 a b s hs

lemma floor_const_of_check {p1 q1 p2 q2 m : ℕ} {x : ℝ} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hx1 : (p1 : ℝ) / q1 < x) (hx2 : x < (p2 : ℝ) / q2)
    (hble : m * p2 ≤ (m * p1 / q1 + 1) * q2) :
    ⌊(m : ℝ) * x⌋ = ((m * p1 / q1 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]; push_cast
  have hq1r : (0 : ℝ) < q1 := Nat.cast_pos.mpr hq1
  have hq2r : (0 : ℝ) < q2 := Nat.cast_pos.mpr hq2
  constructor
  · have h1 : ((m * p1 / q1 : ℕ) : ℝ) * q1 ≤ (m : ℝ) * p1 := by exact_mod_cast Nat.div_mul_le_self (m * p1) q1
    have h2 : ((m * p1 / q1 : ℕ) : ℝ) ≤ (m : ℝ) * ((p1 : ℝ) / q1) := by
      rw [← mul_div_assoc, le_div_iff₀ hq1r]; exact h1
    exact h2.trans (mul_le_mul_of_nonneg_left hx1.le (Nat.cast_nonneg m))
  · have h1 : (m : ℝ) * p2 ≤ ((m * p1 / q1 : ℕ) + 1 : ℝ) * q2 := by exact_mod_cast hble
    have h2 : (m : ℝ) * ((p2 : ℝ) / q2) ≤ ((m * p1 / q1 : ℕ) : ℝ) + 1 := by
      rw [← mul_div_assoc, div_le_iff₀ hq2r]; exact h1
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · simp
    · exact (mul_lt_mul_of_pos_left hx2 (Nat.cast_pos.mpr hm)).trans_le h2

lemma fract_lt_of_ordOkPair {p1 q1 p2 q2 m1 m2 : ℕ} {x : ℝ}
    (hq1 : 0 < q1) (hq2 : 0 < q2) (hx1 : (p1 : ℝ) / q1 < x) (hx2 : x < (p2 : ℝ) / q2)
    (hf1 : ⌊(m1 : ℝ) * x⌋ = ((m1 * p1 / q1 : ℕ) : ℤ))
    (hf2 : ⌊(m2 : ℝ) * x⌋ = ((m2 * p1 / q1 : ℕ) : ℤ))
    (hok : ordOkPair p1 q1 p2 q2 m1 m2 = true) :
    Int.fract ((m1 : ℝ) * x) < Int.fract ((m2 : ℝ) * x) := by
  simp only [ordOkPair, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
  have hq1r : (0 : ℝ) < q1 := Nat.cast_pos.mpr hq1
  have hq2r : (0 : ℝ) < q2 := Nat.cast_pos.mpr hq2
  have ha : (m1 : ℝ) * ((p1 : ℝ) / q1) - ((m1 * p1 / q1 : ℕ) : ℝ) ≤ (m2 : ℝ) * ((p1 : ℝ) / q1) - ((m2 * p1 / q1 : ℕ) : ℝ) := by
    have h : (m1 : ℝ) * p1 + ((m2 * p1 / q1 : ℕ) : ℝ) * q1 ≤ (m2 : ℝ) * p1 + ((m1 * p1 / q1 : ℕ) : ℝ) * q1 := by exact_mod_cast hok.1.1
    rw [← sub_nonneg]; field_simp [hq1r.ne']; linarith
  have hb : (m1 : ℝ) * ((p2 : ℝ) / q2) - ((m1 * p1 / q1 : ℕ) : ℝ) ≤ (m2 : ℝ) * ((p2 : ℝ) / q2) - ((m2 * p1 / q1 : ℕ) : ℝ) := by
    have h : (m1 : ℝ) * p2 + ((m2 * p1 / q1 : ℕ) : ℝ) * q2 ≤ (m2 : ℝ) * p2 + ((m1 * p1 / q1 : ℕ) : ℝ) * q2 := by exact_mod_cast hok.1.2
    rw [← sub_nonneg]; field_simp [hq2r.ne']; linarith
  set a : ℝ := (p1 : ℝ) / q1; set b : ℝ := (p2 : ℝ) / q2
  have hlen : (0 : ℝ) < b - a := by linarith
  let t : ℝ := (x - a) / (b - a)
  have ht0 : 0 < t := div_pos (by linarith) hlen
  have ht1 : t < 1 := (div_lt_one hlen).mpr (by linarith)
  have hx_eq : x = (1 - t) * a + t * b := by dsimp [t]; field_simp [hlen.ne']; ring
  rw [Int.fract, Int.fract, hf1, hf2, Int.cast_natCast, Int.cast_natCast, hx_eq]
  rcases hok.2 with hlt1 | hlt2
  · have ha' : (m1 : ℝ) * a - ((m1 * p1 / q1 : ℕ) : ℝ) < (m2 : ℝ) * a - ((m2 * p1 / q1 : ℕ) : ℝ) := by
      have h : (m1 : ℝ) * p1 + ((m2 * p1 / q1 : ℕ) : ℝ) * q1 < (m2 : ℝ) * p1 + ((m1 * p1 / q1 : ℕ) : ℝ) * q1 := by exact_mod_cast hlt1
      dsimp [a]; rw [← sub_pos]; field_simp [hq1r.ne']; linarith
    nlinarith
  · have hb' : (m1 : ℝ) * b - ((m1 * p1 / q1 : ℕ) : ℝ) < (m2 : ℝ) * b - ((m2 * p1 / q1 : ℕ) : ℝ) := by
      have h : (m1 : ℝ) * p2 + ((m2 * p1 / q1 : ℕ) : ℝ) * q2 < (m2 : ℝ) * p2 + ((m1 * p1 / q1 : ℕ) : ℝ) * q2 := by exact_mod_cast hlt2
      dsimp [b]; rw [← sub_pos]; field_simp [hq2r.ne']; linarith
    nlinarith

lemma checkMin_sound {v : ℕ} {x y : ℝ} : ∀ (ord : List ℕ) (pos neg accL : ℕ),
    (∀ i j, (hi : i < ord.length) → (hj : j < ord.length) → i < j →
      Int.fract ((ord[i] : ℝ) * x) < Int.fract ((ord[j] : ℝ) * x)) →
    accL = (ord.map wtL).sum →
    checkMin v pos neg accL ord = true →
    (v : ℤ) + (neg : ℤ) ≤ (pos : ℤ) +
      (ord.map fun (m : ℕ) ↦ (if y < Int.fract ((m : ℝ) * x) then (wtL m : ℤ) else 0) +
        (if Int.fract ((m : ℝ) * x) < y then (wtP m : ℤ) - (wtN m : ℤ) else 0)).sum := by
  intro ord
  induction ord with
  | nil =>
    intro pos neg accL _ hacc hchk
    simp only [checkMin, Nat.ble_eq, List.map_nil, List.sum_nil] at hchk hacc ⊢
    omega
  | cons m ms ih =>
    intro pos neg accL hmono hacc hchk
    simp only [checkMin, Bool.and_eq_true, Nat.ble_eq] at hchk
    simp only [List.map_cons, List.sum_cons] at hacc ⊢
    have hacc' : accL - wtL m = (ms.map wtL).sum := by omega
    have htail_sum (hgt : ∀ k ∈ ms, y < Int.fract ((k : ℝ) * x)) :
        (ms.map fun (k : ℕ) ↦ (if y < Int.fract ((k : ℝ) * x) then (wtL k : ℤ) else 0) +
          (if Int.fract ((k : ℝ) * x) < y then (wtP k : ℤ) - (wtN k : ℤ) else 0)).sum = ((ms.map wtL).sum : ℤ) := by
      have h1 : ∀ k ∈ ms, (if y < Int.fract ((k : ℝ) * x) then (wtL k : ℤ) else 0) +
          (if Int.fract ((k : ℝ) * x) < y then (wtP k : ℤ) - (wtN k : ℤ) else 0) = (wtL k : ℤ) := fun k hk ↦ by
        have := hgt k hk; rw [if_pos this, if_neg (not_lt.mpr this.le), add_zero]
      rw [List.map_congr_left h1]; clear h1 hgt hmono hacc hacc' hchk ih
      induction ms with
      | nil => simp
      | cons a as iha => simp [iha]
    have hlt_ms (hle : y ≤ Int.fract ((m : ℝ) * x)) : ∀ k ∈ ms, y < Int.fract ((k : ℝ) * x) := fun k hk ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
      exact lt_of_le_of_lt hle (hmono 0 (j + 1) (by simp) (by simpa using hj) (Nat.zero_lt_succ j))
    rcases lt_trichotomy y (Int.fract ((m : ℝ) * x)) with hlt | heq | hgt
    · rw [if_pos hlt, if_neg (not_lt.mpr hlt.le), add_zero, htail_sum (hlt_ms hlt.le)]; omega
    · rw [htail_sum (hlt_ms heq.le), heq, if_neg (lt_irrefl _), if_neg (lt_irrefl _), add_zero, zero_add]; omega
    · rw [if_neg (not_lt.mpr hgt.le), if_pos hgt, zero_add]
      have hmono' : ∀ i j, (hi : i < ms.length) → (hj : j < ms.length) → i < j →
          Int.fract ((ms[i] : ℝ) * x) < Int.fract ((ms[j] : ℝ) * x) := fun i j hi hj hij ↦
        hmono (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega)
      have := ih (pos + wtP m) (neg + wtN m) (accL - wtL m) hmono' hacc' hchk.2
      push_cast at this; linarith

lemma seg_sound {s : Seg} (hchk : checkSeg s = true) (hperm : s.ord.Perm all23) {x y : ℝ}
    (hx1 : (s.p1 : ℝ) / s.q1 < x) (hx2 : x < (s.p2 : ℝ) / s.q2) :
    (s.v : ℤ) ≤ phi0 x y := by
  rw [show y = Int.fract y + (⌊y⌋ : ℤ) by linarith [Int.floor_add_fract y],
    show x = x + ((0 : ℤ) : ℝ) by simp, phi0_add_int,
    phi0_eq_phiC_add_phiW (Int.fract_nonneg y) (Int.fract_lt_one y)]
  simp only [checkSeg, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hq1, hq2⟩, _⟩, _⟩, _⟩, hfl⟩, hord⟩, hmin⟩
  have hfloor : ∀ m ∈ z81, ⌊(m : ℝ) * x⌋ = ((m * s.p1 / s.q1 : ℕ) : ℤ) := fun m hm ↦
    floor_const_of_check hq1 hq2 hx1 hx2 (hfl m hm)
  have hphiC : phiC x = (segPos s.p1 s.q1 : ℤ) - (segNeg s.p1 s.q1 : ℤ) := by
    have hsum10 (f : ℕ → ℤ) : ∑ u ∈ Icc (1 : ℕ) 10, f u =
        f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
      rw [show Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
      simp; ring
    have hf (m : ℕ) (hm : m ∈ z81) : ⌊(m : ℝ) * x⌋ = ((m * s.p1 / s.q1 : ℕ) : ℤ) := hfloor m hm
    unfold phiC segPos segNeg
    rw [hsum10]; norm_num
    rw [show (91 : ℝ) = ((91 : ℕ) : ℝ) by norm_num, hf 91 (by decide),
      show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, hf 27 (by decide),
      show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, hf 64 (by decide),
      show (33 : ℝ) = ((33 : ℕ) : ℝ) by norm_num, hf 33 (by decide),
      show (29 : ℝ) = ((29 : ℕ) : ℝ) by norm_num, hf 29 (by decide),
      show (62 : ℝ) = ((62 : ℕ) : ℝ) by norm_num, hf 62 (by decide),
      show (31 : ℝ) = ((31 : ℕ) : ℝ) by norm_num, hf 31 (by decide),
      show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, hf 30 (by decide),
      show (61 : ℝ) = ((61 : ℕ) : ℝ) by norm_num, hf 61 (by decide),
      show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, hf 60 (by decide),
      show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, hf 32 (by decide),
      show (59 : ℝ) = ((59 : ℕ) : ℝ) by norm_num, hf 59 (by decide),
      show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, hf 25 (by decide),
      show (58 : ℝ) = ((58 : ℕ) : ℝ) by norm_num, hf 58 (by decide),
      show (23 : ℝ) = ((23 : ℕ) : ℝ) by norm_num, hf 23 (by decide),
      show (34 : ℝ) = ((34 : ℕ) : ℝ) by norm_num, hf 34 (by decide),
      show (57 : ℝ) = ((57 : ℕ) : ℝ) by norm_num, hf 57 (by decide),
      show (21 : ℝ) = ((21 : ℕ) : ℝ) by norm_num, hf 21 (by decide),
      show (35 : ℝ) = ((35 : ℕ) : ℝ) by norm_num, hf 35 (by decide),
      show (56 : ℝ) = ((56 : ℕ) : ℝ) by norm_num, hf 56 (by decide),
      show (19 : ℝ) = ((19 : ℕ) : ℝ) by norm_num, hf 19 (by decide),
      show (36 : ℝ) = ((36 : ℕ) : ℝ) by norm_num, hf 36 (by decide),
      show (55 : ℝ) = ((55 : ℕ) : ℝ) by norm_num, hf 55 (by decide),
      show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, hf 17 (by decide),
      show (37 : ℝ) = ((37 : ℕ) : ℝ) by norm_num, hf 37 (by decide),
      show (54 : ℝ) = ((54 : ℕ) : ℝ) by norm_num, hf 54 (by decide),
      show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, hf 15 (by decide),
      show (38 : ℝ) = ((38 : ℕ) : ℝ) by norm_num, hf 38 (by decide),
      show (53 : ℝ) = ((53 : ℕ) : ℝ) by norm_num, hf 53 (by decide)]
    push_cast; ring
  have hall_z81 : ∀ m ∈ s.ord, m ∈ z81 := fun m hm ↦
    (by decide : ∀ k ∈ all23, k ∈ z81) m (hperm.subset hm)
  have hmono : ∀ i j, (hi : i < s.ord.length) → (hj : j < s.ord.length) → i < j →
      Int.fract ((s.ord[i] : ℝ) * x) < Int.fract ((s.ord[j] : ℝ) * x) := by
    have hstep : ∀ (L : List ℕ), (∀ m ∈ L, m ∈ z81) → checkOrd s.p1 s.q1 s.p2 s.q2 L = true →
        ∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j →
          Int.fract ((L[i] : ℝ) * x) < Int.fract ((L[j] : ℝ) * x) := by
      intro L
      induction L with
      | nil => intro _ _ i _ hi; simp at hi
      | cons a bs ih =>
        cases bs with
        | nil => intro _ _ i j hi hj hij; simp at hi hj; omega
        | cons b cs =>
          intro hsub hco i j hi hj hij
          simp only [checkOrd, Bool.and_eq_true] at hco
          have hab : Int.fract ((a : ℝ) * x) < Int.fract ((b : ℝ) * x) :=
            fract_lt_of_ordOkPair hq1 hq2 hx1 hx2 (hfloor a (hsub a (by simp))) (hfloor b (hsub b (by simp))) hco.1
          have htail := ih (fun m hm ↦ hsub m (by simp [hm])) hco.2
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j' =>
              cases j' with
              | zero => exact hab
              | succ j'' => exact hab.trans (htail 0 (j'' + 1) (by simp) (by simpa using hj) (Nat.zero_lt_succ _))
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' => exact htail i' j' (by simpa using hi) (by simpa using hj) (by omega)
    exact hstep s.ord hall_z81 hord
  have hacc : (13 : ℕ) = (s.ord.map wtL).sum := by
    rw [(hperm.map wtL).sum_eq]; decide
  have hW : phiW x (Int.fract y) = (s.ord.map fun (m : ℕ) ↦ (if Int.fract y < Int.fract ((m : ℝ) * x) then (wtL m : ℤ) else 0) +
      (if Int.fract ((m : ℝ) * x) < Int.fract y then (wtP m : ℤ) - (wtN m : ℤ) else 0)).sum := by
    unfold phiW; exact (hperm.symm.map _).sum_eq
  rw [hphiC, hW]
  have := @checkMin_sound s.v x (Int.fract y) s.ord (segPos s.p1 s.q1) (segNeg s.p1 s.q1) 13 hmono hacc hmin
  linarith

lemma checkSeg_basic {s : Seg} (h : checkSeg s = true) :
    0 < s.q1 ∧ 0 < s.q2 ∧ s.p1 * s.q2 < s.p2 * s.q1 ∧ s.q1 ≤ 33 * s.p1 ∧ s.p2 ≤ s.q2 ∧ 0 < s.p1 ∧ 0 < s.p2 := by
  simp only [checkSeg, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  have hq1 := h.1.1.1.1.1.1.1
  have hq2 := h.1.1.1.1.1.1.2
  have hlt := h.1.1.1.1.1.2
  have h33 := h.1.1.1.1.2
  have hle1 := h.1.1.1.2
  have hp1 : 0 < s.p1 := by omega
  have hp2 : 0 < s.p2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hlt
  exact ⟨hq1, hq2, hlt, h33, hle1, hp1, hp2⟩

lemma checkDisj_le {L : List Seg} (hd : checkDisj L = true) (hchk : L.all checkSeg = true) :
    ∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j →
      (L[i].p2 : ℝ) / L[i].q2 ≤ (L[j].p1 : ℝ) / L[j].q1 := by
  induction L with
  | nil => intro i _ hi; simp at hi
  | cons a bs ih =>
    cases bs with
    | nil => intro i j hi hj hij; simp at hi hj; omega
    | cons b cs =>
      simp only [checkDisj, List.all_cons, Bool.and_eq_true] at hd hchk
      obtain ⟨_, hq2a, _, _, _, _, _⟩ := checkSeg_basic hchk.1
      obtain ⟨hq1b, hq2b, hltb, _, _, _, _⟩ := checkSeg_basic hchk.2.1
      have hq2ar : (0 : ℝ) < a.q2 := Nat.cast_pos.mpr hq2a
      have hq1br : (0 : ℝ) < b.q1 := Nat.cast_pos.mpr hq1b
      have hq2br : (0 : ℝ) < b.q2 := Nat.cast_pos.mpr hq2b
      have hab : (a.p2 : ℝ) / a.q2 ≤ (b.p1 : ℝ) / b.q1 := by
        rw [div_le_div_iff₀ hq2ar hq1br]; exact_mod_cast (Nat.ble_eq.mp hd.1)
      have hblt : (b.p1 : ℝ) / b.q1 < (b.p2 : ℝ) / b.q2 := by
        rw [div_lt_div_iff₀ hq1br hq2br]; exact_mod_cast hltb
      have htail := ih hd.2 (by simpa using hchk.2)
      intro i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => exact hab
          | succ j'' => exact hab.trans (hblt.le.trans (htail 0 (j'' + 1) (by simp) (by simpa using hj) (Nat.zero_lt_succ _)))
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' => exact htail i' j' (by simpa using hi) (by simpa using hj) (by omega)

noncomputable def eCert (C : List Seg) (n p : ℕ) : ℕ :=
  if 91 * n < p ^ 2 ∧ p ≤ 33 * n then
    (C.map fun s ↦ if (s.p1 : ℝ) / s.q1 < Int.fract ((n : ℝ) / p) ∧ Int.fract ((n : ℝ) / p) < (s.p2 : ℝ) / s.q2 then s.v else 0).sum
  else 0

lemma list_map_sum_eq_fin_sum {α β : Type*} [AddCommMonoid β] (L : List α) (f : α → β) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i.1] := by
  have h1 : L.map f = List.ofFn (fun i : Fin L.length ↦ f L[i.1]) := by
    apply List.ext_getElem <;> simp
  rw [h1, List.sum_ofFn]

lemma eCert_spec {C : List Seg} (hchk : C.all checkSeg = true) (hperm : ∀ s ∈ C, s.ord.Perm all23)
    (hdisj : checkDisj C = true) {n p : ℕ} (hpos : 0 < eCert C n p) :
    91 * n < p ^ 2 ∧ p ≤ 33 * n ∧ ∀ y : ℝ, (eCert C n p : ℤ) ≤ phi0 ((n : ℝ) / p) y := by
  have hcond : 91 * n < p ^ 2 ∧ p ≤ 33 * n := by
    by_contra hc; simp [eCert, hc] at hpos
  refine ⟨hcond.1, hcond.2, fun y ↦ ?_⟩
  simp only [eCert, if_pos hcond] at hpos ⊢
  set x : ℝ := Int.fract ((n : ℝ) / p)
  rw [list_map_sum_eq_fin_sum] at hpos ⊢
  have hex : ∃ i : Fin C.length, (C[i.1].p1 : ℝ) / C[i.1].q1 < x ∧ x < (C[i.1].p2 : ℝ) / C[i.1].q2 := by
    by_contra hnone; push Not at hnone
    have h0 : ∑ i : Fin C.length, (if (C[i.1].p1 : ℝ) / C[i.1].q1 < x ∧ x < (C[i.1].p2 : ℝ) / C[i.1].q2 then C[i.1].v else 0) = 0 :=
      sum_eq_zero fun i _ ↦ if_neg fun ⟨h1, h2⟩ ↦ by linarith [hnone i h1]
    omega
  obtain ⟨i, hi1, hi2⟩ := hex
  have huniq : ∀ j : Fin C.length, j ≠ i →
      ¬ ((C[j.1].p1 : ℝ) / C[j.1].q1 < x ∧ x < (C[j.1].p2 : ℝ) / C[j.1].q2) := by
    intro j hji ⟨hj1, hj2⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
    · linarith [checkDisj_le hdisj hchk j.1 i.1 j.2 i.2 hlt]
    · linarith [checkDisj_le hdisj hchk i.1 j.1 i.2 j.2 hgt]
  have hsum_eq : ∑ j : Fin C.length, (if (C[j.1].p1 : ℝ) / C[j.1].q1 < x ∧ x < (C[j.1].p2 : ℝ) / C[j.1].q2 then C[j.1].v else 0) = C[i.1].v := by
    rw [Finset.sum_eq_single i]
    · exact if_pos ⟨hi1, hi2⟩
    · intro j _ hji; exact if_neg (huniq j hji)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum_eq]
  have hmem_i : C[i.1] ∈ C := List.getElem_mem i.2
  have hchk_i : checkSeg C[i.1] = true := (List.all_eq_true.mp hchk) _ hmem_i
  have hle := seg_sound hchk_i (hperm _ hmem_i) (y := y) hi1 hi2
  have hper : phi0 ((n : ℝ) / p) y = phi0 x y := by
    have : (n : ℝ) / p = x + (⌊(n : ℝ) / p⌋ : ℤ) := by dsimp [x]; linarith [Int.floor_add_fract ((n : ℝ) / p)]
    rw [this, show y = y + ((0 : ℤ) : ℝ) by simp, phi0_add_int]; simp
  rwa [hper]

lemma score10_le (s : Seg) (hchk : checkSeg s = true) :
    (score10 s : ℝ) / 100000 ≤
      (s.v : ℝ) * ∑ k ∈ range 10, (1 / ((k : ℝ) + (s.p1 : ℝ) / s.q1) - 1 / ((k : ℝ) + (s.p2 : ℝ) / s.q2)) := by
  obtain ⟨hq1n, hq2n, hlt, _, _, hp1, hp2⟩ := checkSeg_basic hchk
  have hq1 : (0 : ℝ) < s.q1 := Nat.cast_pos.mpr hq1n
  have hq2 : (0 : ℝ) < s.q2 := Nat.cast_pos.mpr hq2n
  have hfold : score10 s = ∑ k ∈ range 10, (100000 * s.v * (s.p2 * s.q1 - s.p1 * s.q2)) / ((k * s.q1 + s.p1) * (k * s.q2 + s.p2)) := by
    unfold score10
    have h1 : ∀ (l : List ℕ) (a : ℕ) (f : ℕ → ℕ), l.foldl (fun acc k ↦ acc + f k) a = a + (l.map f).sum := by
      intro l; induction l with
      | nil => intro a f; simp
      | cons x xs ih => intro a f; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
    rw [h1, zero_add, list_map_sum_eq_fin_sum]
    have h2 : ∀ (n : ℕ) (f : ℕ → ℕ), ∑ i : Fin (List.range n).length, f (List.range n)[i.1] = ∑ k ∈ range n, f k := by
      intro n f
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_nbij (fun i ↦ ⟨i.1, by simpa using i.2⟩) (fun _ _ ↦ mem_univ _)
        (fun a b _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.1, by simp⟩, mem_univ _, Fin.ext rfl⟩)
        (fun i _ ↦ by simp)
    exact h2 10 (fun k ↦ (100000 * s.v * (s.p2 * s.q1 - s.p1 * s.q2)) / ((k * s.q1 + s.p1) * (k * s.q2 + s.p2)))
  rw [hfold, Nat.cast_sum, sum_div, mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  have hd1 : (0 : ℝ) < k * s.q1 + s.p1 := by positivity
  have hd2 : (0 : ℝ) < k * s.q2 + s.p2 := by positivity
  have hdiv : (((100000 * s.v * (s.p2 * s.q1 - s.p1 * s.q2)) / ((k * s.q1 + s.p1) * (k * s.q2 + s.p2)) : ℕ) : ℝ) ≤
      (100000 * (s.v : ℝ) * ((s.p2 : ℝ) * s.q1 - (s.p1 : ℝ) * s.q2)) / (((k : ℝ) * s.q1 + s.p1) * ((k : ℝ) * s.q2 + s.p2)) := by
    have hnat := Nat.cast_div_le (α := ℝ) (m := 100000 * s.v * (s.p2 * s.q1 - s.p1 * s.q2)) (n := (k * s.q1 + s.p1) * (k * s.q2 + s.p2))
    push_cast [Nat.cast_sub hlt.le] at hnat; exact hnat
  calc _ ≤ ((100000 * (s.v : ℝ) * ((s.p2 : ℝ) * s.q1 - (s.p1 : ℝ) * s.q2)) / (((k : ℝ) * s.q1 + s.p1) * ((k : ℝ) * s.q2 + s.p2))) / 100000 :=
        div_le_div_of_nonneg_right hdiv (by norm_num)
    _ = (s.v : ℝ) * (1 / ((k : ℝ) + (s.p1 : ℝ) / s.q1) - 1 / ((k : ℝ) + (s.p2 : ℝ) / s.q2)) := by
        have ha : (k : ℝ) + (s.p1 : ℝ) / s.q1 ≠ 0 := by positivity
        have hb : (k : ℝ) + (s.p2 : ℝ) / s.q2 ≠ 0 := by positivity
        field_simp [hq1.ne', hq2.ne', hd1.ne', hd2.ne', ha, hb]; ring

lemma eventually_176_of_cert (C : List Seg) (hchk : C.all checkSeg = true)
    (hperm : ∀ s ∈ C, s.ord.Perm all23) (hdisj : checkDisj C = true)
    (hscore : 17610000 ≤ (C.map score10).sum)
    (hθ : Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1)) :
    ∀ᶠ n : ℕ in atTop, ∃ e : ℕ → ℕ,
      (∀ p, 0 < e p → 91 * n < p ^ 2 ∧ p ≤ 33 * n ∧ ∀ y : ℝ, (e p : ℤ) ≤ phi0 ((n : ℝ) / p) y) ∧
      (176 : ℝ) * n ≤ ∑ p ∈ (Icc 1 (33 * n)).filter Nat.Prime, (e p : ℝ) * Real.log p := by
  let S : ℝ := ∑ i : Fin C.length, (C[i.1].v : ℝ) *
    ∑ k ∈ range 10, (1 / ((k : ℝ) + (C[i.1].p1 : ℝ) / C[i.1].q1) - 1 / ((k : ℝ) + (C[i.1].p2 : ℝ) / C[i.1].q2))
  have hS : (176.1 : ℝ) ≤ S := by
    have h1 : (176.1 : ℝ) ≤ ((C.map score10).sum : ℝ) / 100000 := by
      have : (17610000 : ℝ) ≤ ((C.map score10).sum : ℝ) := by exact_mod_cast hscore
      linarith
    refine h1.trans ?_
    rw [list_map_sum_eq_fin_sum, Nat.cast_sum, sum_div]
    exact sum_le_sum fun i _ ↦ score10_le C[i.1] ((List.all_eq_true.mp hchk) _ (List.getElem_mem i.2))
  let L : ℕ → ℝ := fun n ↦ ∑ i : Fin C.length, (C[i.1].v : ℝ) *
    ∑ k ∈ range 10, (Chebyshev.theta ((n : ℝ) / ((k : ℝ) + (C[i.1].p1 : ℝ) / C[i.1].q1) - 1) -
      Chebyshev.theta ((n : ℝ) / ((k : ℝ) + (C[i.1].p2 : ℝ) / C[i.1].q2)))
  have hlim : Tendsto (fun n : ℕ ↦ L n / (n : ℝ)) atTop (𝓝 S) := by
    have hterm (c : ℝ) (hc : 0 < c) (d : ℝ) :
        Tendsto (fun n : ℕ ↦ Chebyshev.theta ((n : ℝ) / c - d) / (n : ℝ)) atTop (𝓝 (1 / c)) := by
      have harg : Tendsto (fun n : ℕ ↦ (n : ℝ) / c - d) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_div_const hc).atTop_add tendsto_const_nhds
      have h1 := hθ.comp harg
      have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / c - d) / (n : ℝ)) atTop (𝓝 (1 / c)) := by
        have h0 : Tendsto (fun n : ℕ ↦ 1 / c - d / (n : ℝ)) atTop (𝓝 (1 / c)) := by
          have := (tendsto_const_nhds (x := 1 / c)).sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := d))
          simpa using this
        refine h0.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hn0, hc.ne']
      refine (by simpa using h1.mul h2 : Tendsto (fun n : ℕ ↦ (Chebyshev.theta ((n : ℝ) / c - d) / ((n : ℝ) / c - d)) * (((n : ℝ) / c - d) / (n : ℝ))) atTop (𝓝 (1 / c))).congr' ?_
      filter_upwards [harg.eventually_gt_atTop 0] with n hn
      rw [div_mul_div_cancel₀ hn.ne']
    have hsum : Tendsto (fun n : ℕ ↦ ∑ i : Fin C.length, (C[i.1].v : ℝ) *
        ∑ k ∈ range 10, (Chebyshev.theta ((n : ℝ) / ((k : ℝ) + (C[i.1].p1 : ℝ) / C[i.1].q1) - 1) / (n : ℝ) -
          Chebyshev.theta ((n : ℝ) / ((k : ℝ) + (C[i.1].p2 : ℝ) / C[i.1].q2)) / (n : ℝ))) atTop (𝓝 S) := by
      refine tendsto_finsetSum _ fun i _ ↦ Tendsto.const_mul _ (tendsto_finsetSum _ fun k _ ↦ ?_)
      obtain ⟨hq1n, hq2n, _, _, _, hp1n, hp2n⟩ := checkSeg_basic ((List.all_eq_true.mp hchk) _ (List.getElem_mem i.2))
      have hq1 : (0 : ℝ) < C[i.1].q1 := Nat.cast_pos.mpr hq1n
      have hq2 : (0 : ℝ) < C[i.1].q2 := Nat.cast_pos.mpr hq2n
      have hp1 : (0 : ℝ) < C[i.1].p1 := Nat.cast_pos.mpr hp1n
      have hp2 : (0 : ℝ) < C[i.1].p2 := Nat.cast_pos.mpr hp2n
      simpa using (hterm _ (by positivity) 1).sub (hterm _ (by positivity) 0)
    refine hsum.congr fun n ↦ ?_
    dsimp [L]; rw [sum_div]; refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_div_assoc, sum_div]; congr 1; refine sum_congr rfl fun k _ ↦ by ring
  filter_upwards [eventually_ge_atTop 10000, hlim.eventually (Ioi_mem_nhds (by linarith : (176 : ℝ) < S))] with n hn hLn
  refine ⟨eCert C n, fun p hp ↦ eCert_spec hchk hperm hdisj hp, ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h176 : (176 : ℝ) * n ≤ L n := by
    have : (176 : ℝ) < L n / n := hLn
    exact ((lt_div_iff₀ hn0).mp this).le
  refine h176.trans ?_
  have hsum_e : ∑ p ∈ (Icc 1 (33 * n)).filter Nat.Prime, (eCert C n p : ℝ) * Real.log p =
      ∑ i : Fin C.length, (C[i.1].v : ℝ) *
        ∑ p ∈ ((Icc 1 (33 * n)).filter Nat.Prime).filter (fun p ↦ 91 * n < p ^ 2 ∧
          (C[i.1].p1 : ℝ) / C[i.1].q1 < Int.fract ((n : ℝ) / p) ∧ Int.fract ((n : ℝ) / p) < (C[i.1].p2 : ℝ) / C[i.1].q2),
          Real.log p := by
    have hpt (p : ℕ) (hp : p ∈ (Icc 1 (33 * n)).filter Nat.Prime) :
        (eCert C n p : ℝ) * Real.log p = ∑ i : Fin C.length,
          if 91 * n < p ^ 2 ∧ (C[i.1].p1 : ℝ) / C[i.1].q1 < Int.fract ((n : ℝ) / p) ∧
              Int.fract ((n : ℝ) / p) < (C[i.1].p2 : ℝ) / C[i.1].q2
          then (C[i.1].v : ℝ) * Real.log p else 0 := by
      have hp33 : p ≤ 33 * n := (mem_Icc.mp (mem_filter.mp hp).1).2
      unfold eCert
      by_cases h91 : 91 * n < p ^ 2
      · rw [if_pos ⟨h91, hp33⟩, list_map_sum_eq_fin_sum, Nat.cast_sum, sum_mul]
        refine sum_congr rfl fun i _ ↦ by simp only [h91, true_and]; split_ifs <;> simp
      · simp [h91]
    rw [sum_congr rfl hpt, sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, ← sum_filter]
  rw [hsum_e]
  dsimp [L]
  refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  set s := C[i.1]
  obtain ⟨hq1n, hq2n, hlt, h33, hle1, hp1n, hp2n⟩ := checkSeg_basic ((List.all_eq_true.mp hchk) _ (List.getElem_mem i.2))
  have hq1 : (0 : ℝ) < s.q1 := Nat.cast_pos.mpr hq1n
  have hq2 : (0 : ℝ) < s.q2 := Nat.cast_pos.mpr hq2n
  have hp1 : (0 : ℝ) < s.p1 := Nat.cast_pos.mpr hp1n
  have hp2 : (0 : ℝ) < s.p2 := Nat.cast_pos.mpr hp2n
  have ha_ge : (1 : ℝ) / 33 ≤ (s.p1 : ℝ) / s.q1 := by
    rw [div_le_div_iff₀ (by norm_num) hq1]; linarith [show (s.q1 : ℝ) ≤ 33 * s.p1 by exact_mod_cast h33]
  have hb_le : (s.p2 : ℝ) / s.q2 ≤ 1 := (div_le_one hq2).mpr (by exact_mod_cast hle1)
  have hab : (s.p1 : ℝ) / s.q1 < (s.p2 : ℝ) / s.q2 := by rw [div_lt_div_iff₀ hq1 hq2]; exact_mod_cast hlt
  let P (k : ℕ) : Finset ℕ := (Ioc ⌊(n : ℝ) / ((k : ℝ) + (s.p2 : ℝ) / s.q2)⌋₊ ⌊(n : ℝ) / ((k : ℝ) + (s.p1 : ℝ) / s.q1) - 1⌋₊).filter Nat.Prime
  have htheta_diff (k : ℕ) :
      Chebyshev.theta ((n : ℝ) / ((k : ℝ) + (s.p1 : ℝ) / s.q1) - 1) -
        Chebyshev.theta ((n : ℝ) / ((k : ℝ) + (s.p2 : ℝ) / s.q2)) ≤ ∑ p ∈ P k, Real.log p := by
    unfold Chebyshev.theta
    by_cases hle : ⌊(n : ℝ) / ((k : ℝ) + (s.p2 : ℝ) / s.q2)⌋₊ ≤ ⌊(n : ℝ) / ((k : ℝ) + (s.p1 : ℝ) / s.q1) - 1⌋₊
    · have hsub : (Ioc 0 ⌊(n : ℝ) / ((k : ℝ) + (s.p1 : ℝ) / s.q1) - 1⌋₊).filter Nat.Prime \
          (Ioc 0 ⌊(n : ℝ) / ((k : ℝ) + (s.p2 : ℝ) / s.q2)⌋₊).filter Nat.Prime = P k := by
        ext p; simp only [P, Finset.mem_sdiff, mem_filter, mem_Ioc]; constructor
        · rintro ⟨⟨⟨h0, h1⟩, hp⟩, h2⟩
          refine ⟨⟨?_, h1⟩, hp⟩; by_contra hle2; exact h2 ⟨⟨h0, not_lt.mp hle2⟩, hp⟩
        · rintro ⟨⟨h1, h2⟩, hp⟩
          exact ⟨⟨⟨by omega, h2⟩, hp⟩, fun ⟨⟨_, h3⟩, _⟩ ↦ by omega⟩
      have hinc : (Ioc 0 ⌊(n : ℝ) / ((k : ℝ) + (s.p2 : ℝ) / s.q2)⌋₊).filter Nat.Prime ⊆
          (Ioc 0 ⌊(n : ℝ) / ((k : ℝ) + (s.p1 : ℝ) / s.q1) - 1⌋₊).filter Nat.Prime :=
        filter_subset_filter _ (Ioc_subset_Ioc_right hle)
      rw [← sum_sdiff hinc, add_sub_cancel_right, hsub]
    · push Not at hle
      have hmono : ∑ p ∈ (Ioc 0 ⌊(n : ℝ) / ((k : ℝ) + (s.p1 : ℝ) / s.q1) - 1⌋₊).filter Nat.Prime, Real.log p ≤
          ∑ p ∈ (Ioc 0 ⌊(n : ℝ) / ((k : ℝ) + (s.p2 : ℝ) / s.q2)⌋₊).filter Nat.Prime, Real.log p :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_right hle.le))
          fun p hp _ ↦ Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
      have hnn : 0 ≤ ∑ p ∈ P k, Real.log p := sum_nonneg fun p hp ↦ Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
      linarith
  refine (sum_le_sum fun k _ ↦ htheta_diff k).trans ?_
  have hsub_tot : (range 10).biUnion P ⊆ ((Icc 1 (33 * n)).filter Nat.Prime).filter (fun p ↦ 91 * n < p ^ 2 ∧
      (s.p1 : ℝ) / s.q1 < Int.fract ((n : ℝ) / p) ∧ Int.fract ((n : ℝ) / p) < (s.p2 : ℝ) / s.q2) := by
    intro p hp
    obtain ⟨k, hk, hpk⟩ := mem_biUnion.mp hp
    have hk10 : k < 10 := mem_range.mp hk
    have hp_pr : p.Prime := (mem_filter.mp hpk).2
    have hIoc := mem_Ioc.mp (mem_filter.mp hpk).1
    have hden1 : (0 : ℝ) < (k : ℝ) + (s.p1 : ℝ) / s.q1 := by positivity
    have hden2 : (0 : ℝ) < (k : ℝ) + (s.p2 : ℝ) / s.q2 := by positivity
    have hlo : (n : ℝ) / ((k : ℝ) + (s.p2 : ℝ) / s.q2) < p := (Nat.floor_lt (by positivity)).mp hIoc.1
    have hhi : (p : ℝ) ≤ (n : ℝ) / ((k : ℝ) + (s.p1 : ℝ) / s.q1) - 1 := by
      have hnn : 0 ≤ (n : ℝ) / ((k : ℝ) + (s.p1 : ℝ) / s.q1) - 1 := by
        have : (k : ℝ) + (s.p1 : ℝ) / s.q1 ≤ 10 := by linarith [show (k : ℝ) ≤ 9 by exact_mod_cast (by omega : k ≤ 9)]
        have : (1 : ℝ) ≤ (n : ℝ) / ((k : ℝ) + (s.p1 : ℝ) / s.q1) := by rw [one_le_div hden1]; linarith [show (10000 : ℝ) ≤ n by exact_mod_cast hn]
        linarith
      exact (Nat.le_floor_iff hnn).mp hIoc.2
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
    have hnp_gt : (k : ℝ) + (s.p1 : ℝ) / s.q1 < (n : ℝ) / p := by
      rw [lt_div_iff₀ hp0, ← lt_div_iff₀' hden1]; linarith
    have hnp_lt : (n : ℝ) / p < (k : ℝ) + (s.p2 : ℝ) / s.q2 := by
      rw [div_lt_iff₀ hp0, ← div_lt_iff₀' hden2]; exact hlo
    have hfl : ⌊(n : ℝ) / p⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [show (0 : ℝ) < (s.p1 : ℝ) / s.q1 by positivity]
    have hfr : Int.fract ((n : ℝ) / p) = (n : ℝ) / p - k := by rw [Int.fract, hfl]; push_cast; rfl
    have hp33 : p ≤ 33 * n := by
      have h1 : (p : ℝ) ≤ 33 * n := by
        have h2 : (n : ℝ) / ((k : ℝ) + (s.p1 : ℝ) / s.q1) ≤ (n : ℝ) / (1 / 33) :=
          div_le_div_of_nonneg_left hn0.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        linarith
      exact_mod_cast h1
    have h91 : 91 * n < p ^ 2 := by
      have h1 : (n : ℝ) / 10 < p := by
        have : (k : ℝ) + (s.p2 : ℝ) / s.q2 ≤ 10 := by linarith [show (k : ℝ) ≤ 9 by exact_mod_cast (by omega : k ≤ 9)]
        exact (div_le_div_of_nonneg_left hn0.le hden2 this).trans_lt hlo
      have h2 : (91 : ℝ) * n < (p : ℝ) ^ 2 := by
        have hn10000 : (10000 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      exact_mod_cast h2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pr.one_le, hp33⟩, hp_pr⟩, h91, ?_, ?_⟩ <;> (rw [hfr]; linarith)
  have hdisj_k : (range 10 : Set ℕ).PairwiseDisjoint P := by
    intro k1 hk1 k2 hk2 hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1p hp2p
    have hfl_of (k : ℕ) (hk : k ∈ range 10) (hpk : p ∈ P k) : ⌊(n : ℝ) / p⌋ = (k : ℤ) := by
      have hIoc := mem_Ioc.mp (mem_filter.mp hpk).1
      have hp_pr := (mem_filter.mp hpk).2
      have hden1 : (0 : ℝ) < (k : ℝ) + (s.p1 : ℝ) / s.q1 := by positivity
      have hden2 : (0 : ℝ) < (k : ℝ) + (s.p2 : ℝ) / s.q2 := by positivity
      have hlo : (n : ℝ) / ((k : ℝ) + (s.p2 : ℝ) / s.q2) < p := (Nat.floor_lt (by positivity)).mp hIoc.1
      have hhi : (p : ℝ) ≤ (n : ℝ) / ((k : ℝ) + (s.p1 : ℝ) / s.q1) - 1 := by
        have hk10 : k < 10 := mem_range.mp hk
        have : (k : ℝ) + (s.p1 : ℝ) / s.q1 ≤ 10 := by linarith [show (k : ℝ) ≤ 9 by exact_mod_cast (by omega : k ≤ 9)]
        have : (1 : ℝ) ≤ (n : ℝ) / ((k : ℝ) + (s.p1 : ℝ) / s.q1) := by rw [one_le_div hden1]; linarith [show (10000 : ℝ) ≤ n by exact_mod_cast hn]
        exact (Nat.le_floor_iff (by linarith)).mp hIoc.2
      have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
      have hnp_gt : (k : ℝ) + (s.p1 : ℝ) / s.q1 < (n : ℝ) / p := by rw [lt_div_iff₀ hp0, ← lt_div_iff₀' hden1]; linarith
      have hnp_lt : (n : ℝ) / p < (k : ℝ) + (s.p2 : ℝ) / s.q2 := by rw [div_lt_iff₀ hp0, ← div_lt_iff₀' hden2]; exact hlo
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [show (0 : ℝ) < (s.p1 : ℝ) / s.q1 by positivity]
    have h1 := hfl_of k1 hk1 hp1p; have h2 := hfl_of k2 hk2 hp2p
    exact hne (by exact_mod_cast h1.symm.trans h2)
  rw [← sum_biUnion hdisj_k]
  exact sum_le_sum_of_subset_of_nonneg hsub_tot fun p hp _ ↦
    Real.log_nonneg (by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.one_le)

theorem eventually_176_le_log_Phi (hθ : Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1)) :
    ∀ᶠ n : ℕ in atTop, ∃ e : ℕ → ℕ,
      (∀ p, 0 < e p → 91 * n < p ^ 2 ∧ p ≤ 33 * n ∧ ∀ y : ℝ, (e p : ℤ) ≤ phi0 ((n : ℝ) / p) y) ∧
      (176 : ℝ) * n ≤ ∑ p ∈ (Icc 1 (33 * n)).filter Nat.Prime, (e p : ℝ) * Real.log p :=
  eventually_176_of_cert genCert cert_valid.1 (fun _ ↦ genCert_perm) cert_valid.2.1 cert_valid.2.2 hθ

end Sec2

namespace Sec3

open scoped Real BigOperators
open Complex Filter Topology MeasureTheory Set Finset

noncomputable def rectInt (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  ((∫ x in a..b, f (x + c * I)) - (∫ x in a..b, f (x + d * I))) +
  I * (∫ y in c..d, f (b + y * I)) - I * (∫ y in c..d, f (a + y * I))

noncomputable def cotK (z : ℂ) : ℂ :=
  2 * (π : ℂ) ^ 3 * Complex.cos ((π : ℂ) * z) / Complex.sin ((π : ℂ) * z) ^ 3

lemma sin_half_add_mul_I (y : ℝ) : Complex.sin ((π : ℂ) * ((1 / 2 : ℂ) + y * I)) = (Real.cosh (π * y) : ℂ) := by
  rw [mul_add, mul_one_div, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, one_mul, zero_mul, add_zero,
    ← mul_assoc, Complex.cos_mul_I, ← Complex.ofReal_mul, Complex.ofReal_cosh]

lemma cos_half_add_mul_I (y : ℝ) : Complex.cos ((π : ℂ) * ((1 / 2 : ℂ) + y * I)) = -(Real.sinh (π * y) : ℂ) * I := by
  rw [mul_add, mul_one_div, Complex.cos_add, Complex.cos_pi_div_two, Complex.sin_pi_div_two, zero_mul, one_mul, zero_sub,
    ← mul_assoc, Complex.sin_mul_I, ← Complex.ofReal_mul, Complex.ofReal_sinh]; ring

lemma sin_add_nat_pi (z : ℂ) (M : ℕ) : Complex.sin ((π : ℂ) * ((M : ℂ) + z)) = (-1 : ℂ) ^ M * Complex.sin ((π : ℂ) * z) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, show (π : ℂ) * ((k : ℂ) + 1 + z) = (π : ℂ) * ((k : ℂ) + z) + π by ring,
      Complex.sin_add_pi, ih, pow_succ]; ring

lemma cos_add_nat_pi (z : ℂ) (M : ℕ) : Complex.cos ((π : ℂ) * ((M : ℂ) + z)) = (-1 : ℂ) ^ M * Complex.cos ((π : ℂ) * z) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, show (π : ℂ) * ((k : ℂ) + 1 + z) = (π : ℂ) * ((k : ℂ) + z) + π by ring,
      Complex.cos_add_pi, ih, pow_succ]; ring

lemma cotK_add_nat (z : ℂ) (M : ℕ) : cotK ((M : ℂ) + z) = cotK z := by
  unfold cotK
  rw [cos_add_nat_pi, sin_add_nat_pi, mul_pow, show ((-1 : ℂ) ^ M) ^ 3 = (-1 : ℂ) ^ M * ((-1 : ℂ) ^ M) ^ 2 by ring,
    show ((-1 : ℂ) ^ M) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow], mul_one]
  by_cases hs : Complex.sin ((π : ℂ) * z) = 0
  · simp [hs]
  · have hne : (-1 : ℂ) ^ M ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hs, hne]

lemma cot_bound_hor {x y : ℝ} (hy : 1 ≤ |y|) :
    ‖Complex.cos ((π : ℂ) * (x + y * I)) / Complex.sin ((π : ℂ) * (x + y * I))‖ ≤ 2 := by
  have hpi : 3 ≤ π := by linarith [Real.pi_gt_three]
  have he : 4 ≤ Real.exp (2 * π * |y|) := by
    have h1 : (2 : ℝ) ≤ 2 * π * |y| := by nlinarith
    have h2 := Real.add_one_le_exp (2 * π * |y|)
    nlinarith
  have hcos : Complex.cos ((π : ℂ) * (x + y * I)) = (cexp (I * ((π : ℂ) * (x + y * I))) + cexp (-(I * ((π : ℂ) * (x + y * I))))) / 2 := by
    rw [Complex.cos]; ring_nf
  have hsin : Complex.sin ((π : ℂ) * (x + y * I)) = (cexp (-(I * ((π : ℂ) * (x + y * I)))) - cexp (I * ((π : ℂ) * (x + y * I)))) * I / 2 := by
    rw [Complex.sin]; ring_nf
  set w : ℂ := I * ((π : ℂ) * (x + y * I))
  have hw_re : w.re = -(π * y) := by dsimp [w]; simp
  have hnw : ‖cexp w‖ = Real.exp (-(π * y)) := by rw [norm_exp, hw_re]
  have hnwn : ‖cexp (-w)‖ = Real.exp (π * y) := by rw [norm_exp, neg_re, hw_re, neg_neg]
  have hrat : Complex.cos ((π : ℂ) * (x + y * I)) / Complex.sin ((π : ℂ) * (x + y * I)) =
      (cexp w + cexp (-w)) / ((cexp (-w) - cexp w) * I) := by
    rw [hcos, hsin]; field_simp
  rw [hrat, norm_div, norm_mul, norm_I, mul_one]
  have hnum : ‖cexp w + cexp (-w)‖ ≤ Real.exp (π * |y|) + Real.exp (-(π * |y|)) := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [hnw, hnwn]; rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h, add_comm]
    · rw [abs_of_nonpos h]; ring_nf
  have hden : Real.exp (π * |y|) - Real.exp (-(π * |y|)) ≤ ‖cexp (-w) - cexp w‖ := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
      calc Real.exp (π * y) - Real.exp (-(π * y)) = ‖cexp (-w)‖ - ‖cexp w‖ := by rw [hnwn, hnw]
        _ ≤ ‖cexp (-w) - cexp w‖ := norm_sub_norm_le _ _
    · rw [abs_of_nonpos h, mul_neg, neg_neg, ← norm_neg, neg_sub]
      calc Real.exp (-(π * y)) - Real.exp (π * y) = ‖cexp w‖ - ‖cexp (-w)‖ := by rw [hnw, hnwn]
        _ ≤ ‖cexp w - cexp (-w)‖ := norm_sub_norm_le _ _
  have hpos_den : 0 < Real.exp (π * |y|) - Real.exp (-(π * |y|)) := by
    have : Real.exp (-(π * |y|)) < Real.exp (π * |y|) := Real.exp_lt_exp.mpr (by nlinarith)
    linarith
  have hmul : Real.exp (π * |y|) * Real.exp (-(π * |y|)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq : Real.exp (π * |y|) * Real.exp (π * |y|) = Real.exp (2 * π * |y|) := by rw [← Real.exp_add]; congr 1; ring
  have hbound : Real.exp (π * |y|) + Real.exp (-(π * |y|)) ≤ 2 * (Real.exp (π * |y|) - Real.exp (-(π * |y|))) := by
    have : 3 * Real.exp (-(π * |y|)) ≤ Real.exp (π * |y|) := by
      have hp : 0 < Real.exp (π * |y|) := Real.exp_pos _
      nlinarith
    linarith
  exact (div_le_div₀ (by positivity) hnum hpos_den hden).trans ((div_le_iff₀ hpos_den).mpr hbound)

lemma cot_bound_half (y : ℝ) :
    ‖Complex.cos ((π : ℂ) * ((1 / 2 : ℂ) + y * I)) / Complex.sin ((π : ℂ) * ((1 / 2 : ℂ) + y * I))‖ ≤ 1 := by
  rw [cos_half_add_mul_I, sin_half_add_mul_I, norm_div, norm_mul, norm_neg, norm_I, mul_one,
    norm_real, norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le, Real.norm_eq_abs, div_le_one (Real.cosh_pos _)]
  have := Real.cosh_sq_sub_sinh_sq (π * y)
  have hle : Real.sinh (π * y) ^ 2 ≤ Real.cosh (π * y) ^ 2 := by linarith
  exact (sq_le_sq.mp hle).trans_eq (abs_of_pos (Real.cosh_pos _))

lemma norm_cotK_half_le (y : ℝ) :
    ‖cotK ((1 / 2 : ℂ) + y * I)‖ ≤ 8 * π ^ 3 * Real.exp (-(2 * π * |y|)) := by
  unfold cotK
  rw [cos_half_add_mul_I, sin_half_add_mul_I, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_neg, norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_real, norm_real, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (Real.cosh_pos _).le, Real.norm_eq_abs]
  have hcosh : Real.exp (π * |y|) / 2 ≤ Real.cosh (π * y) := by
    rw [Real.cosh_eq]
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(π * y))]
    · rw [abs_of_nonpos h, mul_neg]; linarith [Real.exp_pos (π * y)]
  have hsinh : |Real.sinh (π * y)| ≤ Real.cosh (π * y) := by
    have := Real.cosh_sq_sub_sinh_sq (π * y)
    have hle : Real.sinh (π * y) ^ 2 ≤ Real.cosh (π * y) ^ 2 := by linarith
    exact (sq_le_sq.mp hle).trans_eq (abs_of_pos (Real.cosh_pos _))
  have hcpos : 0 < Real.cosh (π * y) := Real.cosh_pos _
  calc 2 * π ^ 3 * |Real.sinh (π * y)| / Real.cosh (π * y) ^ 3
      ≤ 2 * π ^ 3 * Real.cosh (π * y) / Real.cosh (π * y) ^ 3 := by gcongr
    _ = 2 * π ^ 3 / Real.cosh (π * y) ^ 2 := by field_simp [hcpos.ne']
    _ ≤ 2 * π ^ 3 / (Real.exp (π * |y|) / 2) ^ 2 := by gcongr
    _ = 8 * π ^ 3 * Real.exp (-(2 * π * |y|)) := by
        rw [Real.exp_neg, show 2 * π * |y| = π * |y| + π * |y| by ring, Real.exp_add]
        have he : 0 < Real.exp (π * |y|) := Real.exp_pos _
        field_simp [he.ne']; ring

lemma integrable_inv_pow_add_sq {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 2 ≤ k) :
    Integrable (fun y : ℝ ↦ (c ^ 2 + y ^ 2) ^ (-(k : ℝ) / 2)) := by
  have hdom : Integrable (fun y : ℝ ↦ (min c 1) ^ (-(k : ℝ)) * (1 + y ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq).const_mul _
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ (c ^ 2 + y ^ 2) ^ (-(k : ℝ) / 2)) volume :=
    ((continuous_const.add (continuous_pow 2)).rpow_const fun y ↦
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hc) (sq_nonneg y)))).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
  have hpos : 0 < c ^ 2 + y ^ 2 := by positivity
  have hm : 0 < min c 1 := lt_min hc one_pos
  have hsq : (min c 1) ^ 2 * (1 + y ^ 2) ≤ c ^ 2 + y ^ 2 := by
    have h1 : (min c 1) ^ 2 ≤ c ^ 2 := by nlinarith [min_le_left c 1]
    have h2 : (min c 1) ^ 2 ≤ 1 := by nlinarith [min_le_right c 1]
    nlinarith [sq_nonneg y]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  have h1 : (c ^ 2 + y ^ 2) ^ (-(k : ℝ) / 2) ≤ ((min c 1) ^ 2 * (1 + y ^ 2)) ^ (-(k : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine h1.trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (min c 1) 2, ← Real.rpow_mul hm.le,
    show ((2 : ℕ) : ℝ) * (-(k : ℝ) / 2) = -(k : ℝ) by push_cast; ring]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hm.le _)
  rw [show (1 + y ^ 2)⁻¹ = (1 + y ^ 2) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg y])
    (by have h2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith)

lemma norm_add_mul_I_ge {c y : ℝ} (_hc : 0 < c) : √(c ^ 2 + y ^ 2) = ‖(c : ℂ) + y * I‖ := by
  rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]

lemma ibp_cotK (i : ℕ) (hi : 1 ≤ i) {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ ↦ (((1 / 2 : ℂ) + y * I) + a)⁻¹ ^ i * cotK ((1 / 2 : ℂ) + y * I)) ∧
    (∫ y : ℝ, (((1 / 2 : ℂ) + y * I) + a)⁻¹ ^ i * cotK ((1 / 2 : ℂ) + y * I)) =
      ∫ y : ℝ, ((i * (i + 1) : ℕ) : ℂ) / (((1 / 2 : ℂ) + y * I) + a) ^ (i + 2) *
        ((π : ℂ) * Complex.cos ((π : ℂ) * ((1 / 2 : ℂ) + y * I)) / Complex.sin ((π : ℂ) * ((1 / 2 : ℂ) + y * I))) := by
  set c : ℝ := 1 / 2 + a
  have hc : 0 < c := by dsimp [c]; linarith
  have hw_eq (y : ℝ) : ((1 / 2 : ℂ) + y * I) + a = (c : ℂ) + y * I := by dsimp [c]; push_cast; ring
  have hw_ne (y : ℝ) : (c : ℂ) + y * I ≠ 0 := fun h ↦ by have := congrArg re h; simp at this; linarith
  have hw_norm (y : ℝ) : c ≤ ‖(c : ℂ) + y * I‖ := by simpa [abs_of_pos hc] using abs_re_le_norm ((c : ℂ) + y * I)
  have hsin_ne (y : ℝ) : Complex.sin ((π : ℂ) * ((1 / 2 : ℂ) + y * I)) ≠ 0 := by
    rw [sin_half_add_mul_I]; exact ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  let u (y : ℝ) : ℂ := ((c : ℂ) + y * I)⁻¹ ^ i
  let u1 (y : ℝ) : ℂ := -(i : ℂ) * I * ((c : ℂ) + y * I)⁻¹ ^ (i + 1)
  let u2 (y : ℝ) : ℂ := -((i * (i + 1) : ℕ) : ℂ) * ((c : ℂ) + y * I)⁻¹ ^ (i + 2)
  let v (y : ℝ) : ℂ := (π : ℂ) * Complex.cos ((π : ℂ) * ((1 / 2 : ℂ) + y * I)) / Complex.sin ((π : ℂ) * ((1 / 2 : ℂ) + y * I))
  let v1 (y : ℝ) : ℂ := -((π : ℂ) ^ 2 * I) / Complex.sin ((π : ℂ) * ((1 / 2 : ℂ) + y * I)) ^ 2
  let v2 (y : ℝ) : ℂ := -cotK ((1 / 2 : ℂ) + y * I)
  have hdu (y : ℝ) : HasDerivAt u (u1 y) y := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have h1 : HasDerivAt (fun t : ℝ ↦ (c : ℂ) + t * I) I y := by simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (c : ℂ)
    have hne : (c : ℂ) + y * I ≠ 0 := hw_ne y
    refine ((h1.inv hne).pow (k + 1)).congr_deriv ?_
    dsimp [u1]; generalize (c : ℂ) + y * I = w at hne ⊢
    push_cast; rw [pow_add, pow_two]; field_simp [hne]; rw [pow_succ', ← mul_assoc, mul_one_div_cancel hne, one_mul]
  have hdu1 (y : ℝ) : HasDerivAt u1 (u2 y) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (c : ℂ) + t * I) I y := by simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (c : ℂ)
    have hne : (c : ℂ) + y * I ≠ 0 := hw_ne y
    refine (((h1.inv hne).pow (i + 1)).const_mul (-(i : ℂ) * I)).congr_deriv ?_
    dsimp [u2]; generalize (c : ℂ) + y * I = w at hne ⊢
    push_cast; rw [pow_add, pow_two]; field_simp [hne]; rw [I_sq]; ring
  have hdv (y : ℝ) : HasDerivAt v (v1 y) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (π : ℂ) * ((1 / 2 : ℂ) + t * I)) ((π : ℂ) * I) y := by
      simpa using (((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (1 / 2 : ℂ)).const_mul (π : ℂ)
    have h2 := ((((Complex.hasDerivAt_cos _).scomp y h1).const_mul (π : ℂ)).div ((Complex.hasDerivAt_sin _).scomp y h1) (hsin_ne y))
    refine h2.congr_deriv ?_
    dsimp [v1, Function.comp, smul_eq_mul]
    have hsn := hsin_ne y
    generalize (π : ℂ) * ((1 / 2 : ℂ) + y * I) = θ at hsn ⊢
    have hsc := Complex.sin_sq_add_cos_sq θ
    field_simp [hsn]; linear_combination -hsc
  have hdv1 (y : ℝ) : HasDerivAt v1 (v2 y) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (π : ℂ) * ((1 / 2 : ℂ) + t * I)) ((π : ℂ) * I) y := by
      simpa using (((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (1 / 2 : ℂ)).const_mul (π : ℂ)
    have h2 := (((Complex.hasDerivAt_sin _).scomp y h1).pow 2).inv (pow_ne_zero 2 (hsin_ne y)) |>.const_mul (-((π : ℂ) ^ 2 * I))
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp [v1]; rw [div_eq_mul_inv])).congr_deriv ?_
    dsimp [v2, cotK, Function.comp, smul_eq_mul]
    have hsn := hsin_ne y
    generalize (π : ℂ) * ((1 / 2 : ℂ) + y * I) = θ at hsn ⊢
    field_simp [hsn]; rw [I_sq]; ring
  have hint_exp : Integrable (fun y : ℝ ↦ Real.exp (-(2 * π * |y|))) := by
    refine integrable_inv_one_add_sq.mono' (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    have ht : 0 ≤ 2 * π * |y| := by positivity
    have h1 : 1 + 2 * π * |y| + (2 * π * |y|) ^ 2 / 2 ≤ Real.exp (2 * π * |y|) := by
      simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg ht 3
    have hpi : 3 ≤ π := by linarith [Real.pi_gt_three]
    have hpi2 : 2 ≤ (2 * π) ^ 2 := by nlinarith
    have hsq : y ^ 2 ≤ (2 * π * |y|) ^ 2 / 2 := by rw [mul_pow, sq_abs]; nlinarith [sq_nonneg y]
    linarith
  have hv2_cont : Continuous v2 := by
    unfold v2 cotK
    exact (((continuous_const.mul (Complex.continuous_cos.comp (by fun_prop))).div
      ((Complex.continuous_sin.comp (by fun_prop)).pow 3) fun y ↦ pow_ne_zero 3 (hsin_ne y))).neg
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun y ↦ (hdu y).continuousAt
  have hu1_cont : Continuous u1 := continuous_iff_continuousAt.mpr fun y ↦ (hdu1 y).continuousAt
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun y ↦ (hdv y).continuousAt
  have hv1_cont : Continuous v1 := continuous_iff_continuousAt.mpr fun y ↦ (hdv1 y).continuousAt
  have hu2_cont : Continuous u2 := by
    unfold u2
    exact continuous_const.mul (((by fun_prop : Continuous fun y : ℝ ↦ (c : ℂ) + y * I).inv₀ hw_ne).pow (i + 2))
  have h_uv2 : Integrable (fun y : ℝ ↦ u y * v2 y) := by
    refine (hint_exp.const_mul (c⁻¹ ^ i * (8 * π ^ 3))).mono' (hu_cont.mul hv2_cont).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, show ‖v2 y‖ = ‖cotK ((1 / 2 : ℂ) + y * I)‖ by dsimp [v2]; rw [norm_neg]]
    have hu : ‖u y‖ ≤ c⁻¹ ^ i := by
      dsimp [u]; rw [norm_pow, norm_inv]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hc (hw_norm y)) i
    calc ‖u y‖ * ‖cotK ((1 / 2 : ℂ) + y * I)‖ ≤ c⁻¹ ^ i * (8 * π ^ 3 * Real.exp (-(2 * π * |y|))) :=
          mul_le_mul hu (norm_cotK_half_le y) (norm_nonneg _) (by positivity)
      _ = c⁻¹ ^ i * (8 * π ^ 3) * Real.exp (-(2 * π * |y|)) := by ring
  have hv1_bd (y : ℝ) : ‖v1 y‖ ≤ 4 * π ^ 2 * Real.exp (-(2 * π * |y|)) := by
    dsimp [v1]
    rw [sin_half_add_mul_I, norm_div, norm_neg, norm_mul, norm_pow, norm_I, mul_one, norm_pow,
      norm_real, norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (Real.cosh_pos _).le]
    have hcosh : Real.exp (π * |y|) / 2 ≤ Real.cosh (π * y) := by
      rw [Real.cosh_eq]; rcases le_total 0 y with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(π * y))]
      · rw [abs_of_nonpos h, mul_neg]; linarith [Real.exp_pos (π * y)]
    calc π ^ 2 / Real.cosh (π * y) ^ 2 ≤ π ^ 2 / (Real.exp (π * |y|) / 2) ^ 2 := by gcongr
      _ = 4 * π ^ 2 * Real.exp (-(2 * π * |y|)) := by
          rw [Real.exp_neg, show 2 * π * |y| = π * |y| + π * |y| by ring, Real.exp_add]
          have he : 0 < Real.exp (π * |y|) := Real.exp_pos _
          field_simp [he.ne']; ring
  have h_u1v1 : Integrable (fun y : ℝ ↦ u1 y * v1 y) := by
    refine (hint_exp.const_mul ((i : ℝ) * c⁻¹ ^ (i + 1) * (4 * π ^ 2))).mono' (hu1_cont.mul hv1_cont).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    have hu1 : ‖u1 y‖ ≤ (i : ℝ) * c⁻¹ ^ (i + 1) := by
      dsimp [u1]; rw [norm_mul, norm_mul, norm_neg, norm_I, mul_one, Complex.norm_natCast, norm_pow, norm_inv]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv_anti₀ hc (hw_norm y)) _) (Nat.cast_nonneg i)
    rw [norm_mul]
    calc ‖u1 y‖ * ‖v1 y‖ ≤ ((i : ℝ) * c⁻¹ ^ (i + 1)) * (4 * π ^ 2 * Real.exp (-(2 * π * |y|))) :=
          mul_le_mul hu1 (hv1_bd y) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h_u2v : Integrable (fun y : ℝ ↦ u2 y * v y) := by
    refine ((integrable_inv_pow_add_sq hc (show 2 ≤ i + 2 by omega)).const_mul (((i * (i + 1) : ℕ) : ℝ) * π)).mono'
      (hu2_cont.mul hv_cont).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul]
    have hv : ‖v y‖ ≤ π := by
      dsimp [v]; rw [mul_div_assoc, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      exact (mul_le_mul_of_nonneg_left (cot_bound_half y) Real.pi_pos.le).trans_eq (mul_one _)
    have hu2 : ‖u2 y‖ = ((i * (i + 1) : ℕ) : ℝ) * (c ^ 2 + y ^ 2) ^ (-((i + 2 : ℕ) : ℝ) / 2) := by
      dsimp [u2]; rw [norm_mul, norm_neg, Complex.norm_natCast, norm_pow, norm_inv, ← norm_add_mul_I_ge hc,
        inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
      congr 2; ring
    rw [hu2]
    calc (((i * (i + 1) : ℕ) : ℝ) * (c ^ 2 + y ^ 2) ^ (-((i + 2 : ℕ) : ℝ) / 2)) * ‖v y‖
        ≤ (((i * (i + 1) : ℕ) : ℝ) * (c ^ 2 + y ^ 2) ^ (-((i + 2 : ℕ) : ℝ) / 2)) * π :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by ring
  have hibp1 : (∫ y : ℝ, u1 y * v1 y + u y * v2 y) = 0 := by
    have htend (F : Filter ℝ) (hF : Tendsto (fun y : ℝ ↦ |y|) F atTop) : Tendsto (fun y : ℝ ↦ u y * v1 y) F (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun y : ℝ ↦ c⁻¹ ^ i * (4 * π ^ 2) * Real.exp (-(2 * π * |y|))) F (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp (hF.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π))))).const_mul (c⁻¹ ^ i * (4 * π ^ 2))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) h0
      rw [norm_mul]
      have hu : ‖u y‖ ≤ c⁻¹ ^ i := by
        dsimp [u]; rw [norm_pow, norm_inv]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hc (hw_norm y)) i
      exact (mul_le_mul hu (hv1_bd y) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h := integral_of_hasDerivAt_of_tendsto (f := fun y ↦ u y * v1 y) (f' := fun y ↦ u1 y * v1 y + u y * v2 y)
      (fun y ↦ (hdu y).mul (hdv1 y)) (h_u1v1.add h_uv2)
      (htend atBot (tendsto_abs_atBot_atTop)) (htend atTop (tendsto_abs_atTop_atTop))
    simpa using h
  have hibp2 : (∫ y : ℝ, u2 y * v y + u1 y * v1 y) = 0 := by
    have htend (F : Filter ℝ) (hF : Tendsto (fun y : ℝ ↦ |y|) F atTop) : Tendsto (fun y : ℝ ↦ u1 y * v y) F (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun y : ℝ ↦ (i : ℝ) * π / |y| ^ (i + 1)) F (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : i + 1 ≠ 0)).comp hF)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
      filter_upwards [hF.eventually_gt_atTop 0] with y hy
      rw [norm_mul]
      have hv : ‖v y‖ ≤ π := by
        dsimp [v]; rw [mul_div_assoc, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        exact (mul_le_mul_of_nonneg_left (cot_bound_half y) Real.pi_pos.le).trans_eq (mul_one _)
      have hy_le : |y| ≤ ‖(c : ℂ) + y * I‖ := by simpa using abs_im_le_norm ((c : ℂ) + y * I)
      have hu1 : ‖u1 y‖ ≤ (i : ℝ) / |y| ^ (i + 1) := by
        dsimp [u1]; rw [norm_mul, norm_mul, norm_neg, norm_I, mul_one, Complex.norm_natCast, norm_pow, norm_inv, div_eq_mul_inv, ← inv_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv_anti₀ hy hy_le) _) (Nat.cast_nonneg i)
      exact (mul_le_mul hu1 hv (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h := integral_of_hasDerivAt_of_tendsto (f := fun y ↦ u1 y * v y) (f' := fun y ↦ u2 y * v y + u1 y * v1 y)
      (fun y ↦ (hdu1 y).mul (hdv y)) (h_u2v.add h_u1v1)
      (htend atBot (tendsto_abs_atBot_atTop)) (htend atTop (tendsto_abs_atTop_atTop))
    simpa using h
  rw [integral_add h_u1v1 h_uv2] at hibp1
  rw [integral_add h_u2v h_u1v1] at hibp2
  have heq : (∫ y : ℝ, u y * cotK ((1 / 2 : ℂ) + y * I)) = ∫ y : ℝ, -(u2 y * v y) := by
    have h1 : (∫ y : ℝ, u y * cotK ((1 / 2 : ℂ) + y * I)) = -(∫ y : ℝ, u y * v2 y) := by
      rw [← integral_neg]; congr 1; ext y; dsimp [v2]; ring
    rw [integral_neg, h1]; linear_combination -hibp1 + hibp2
  simp_rw [hw_eq]
  refine ⟨by simpa [u, v2] using h_uv2.neg, ?_⟩
  simpa [u, u2, v, div_eq_mul_inv, inv_pow] using heq

lemma cot_pole_integral
    (hrect_div : ∀ {f : ℂ → ℂ} {z₀ : ℂ} {a b c d : ℝ},
      a < z₀.re → z₀.re < b → c < z₀.im → z₀.im < d →
      DifferentiableOn ℂ f (Icc a b ×ℂ Icc c d) →
      rectInt (fun z ↦ f z / (z - z₀)) a b c d = 2 * π * I * f z₀)
    (i : ℕ) (hi : 1 ≤ i) {a : ℝ} (ha : 0 < a) :
    (∫ y : ℝ, ((i * (i + 1) : ℕ) : ℂ) / (((1 / 2 : ℂ) + y * I) + a) ^ (i + 2) *
      ((π : ℂ) * Complex.cos ((π : ℂ) * ((1 / 2 : ℂ) + y * I)) / Complex.sin ((π : ℂ) * ((1 / 2 : ℂ) + y * I)))) =
      -2 * (π : ℂ) * ∑' t : ℕ, ((i * (i + 1) : ℕ) : ℂ) / ((t + 1 : ℕ) + (a : ℂ)) ^ (i + 2) := by
  let h (z : ℂ) : ℂ := ((i * (i + 1) : ℕ) : ℂ) / (z + a) ^ (i + 2) *
    ((π : ℂ) * Complex.cos ((π : ℂ) * z) / Complex.sin ((π : ℂ) * z))
  have hcell (r : ℕ) (hr : 1 ≤ r) (R : ℝ) (hR : 1 ≤ R) :
      rectInt h ((r : ℝ) - 1 / 2) ((r : ℝ) + 1 / 2) (-R) R =
        2 * π * I * (((i * (i + 1) : ℕ) : ℂ) / ((r : ℂ) + a) ^ (i + 2)) := by
    let g (z : ℂ) : ℂ := ((i * (i + 1) : ℕ) : ℂ) / (z + a) ^ (i + 2) *
      (Complex.cos ((π : ℂ) * (z - r)) / dslope Complex.sin 0 ((π : ℂ) * (z - r)))
    have hg_diff : DifferentiableOn ℂ g (Icc ((r : ℝ) - 1 / 2) ((r : ℝ) + 1 / 2) ×ℂ Icc (-R) R) := by
      intro z hz
      have hre1 : (r : ℝ) - 1 / 2 ≤ z.re := hz.1.1
      have hre2 : z.re ≤ (r : ℝ) + 1 / 2 := hz.1.2
      have hza : z + a ≠ 0 := fun h0 ↦ by
        have := congrArg re h0; simp at this
        have : (1 : ℝ) ≤ r := by exact_mod_cast hr
        linarith
      have hds_ne : dslope Complex.sin 0 ((π : ℂ) * (z - r)) ≠ 0 := by
        by_cases hzr : z = r
        · subst hzr; simp [dslope_same, Complex.deriv_sin]
        · have hw : (π : ℂ) * (z - r) ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (sub_ne_zero.mpr hzr)
          rw [dslope_of_ne _ hw, slope_def_field, Complex.sin_zero, sub_zero, sub_zero]
          refine div_ne_zero ?_ hw
          intro h0; rw [Complex.sin_eq_zero_iff] at h0; rcases h0 with ⟨k, hk⟩
          have hk' : z - r = k := mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) (by rw [hk]; ring)
          have hre_k : (k : ℝ) = z.re - r := by have := congrArg re hk'; simp at this; linarith
          have hk0 : k = 0 := by
            have : -(1 / 2 : ℝ) ≤ k := by linarith
            have : (k : ℝ) ≤ 1 / 2 := by linarith
            have : -1 < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
            have : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
            omega
          subst hk0; simp at hk'; exact hzr (sub_eq_zero.mp hk')
      have hds_diff : Differentiable ℂ (dslope Complex.sin 0) :=
        differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr Complex.differentiable_sin.differentiableOn)
      have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ (π : ℂ) * (w - r)) z :=
        (differentiableAt_id.sub_const _).const_mul _
      have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ ((i * (i + 1) : ℕ) : ℂ) / (w + a) ^ (i + 2)) z :=
        (differentiableAt_const _).div ((differentiableAt_id.add_const (a : ℂ)).pow (i + 2)) (pow_ne_zero _ hza)
      exact (h1.mul ((Complex.differentiable_cos.differentiableAt.comp z hsub).div
          (hds_diff.differentiableAt.comp z hsub) hds_ne)).differentiableWithinAt
    have hrect := hrect_div (f := g) (z₀ := (r : ℂ)) (a := (r : ℝ) - 1 / 2) (b := (r : ℝ) + 1 / 2) (c := -R) (d := R)
      (by simp) (by simp) (by simp; linarith) (by simp; linarith) hg_diff
    have hgr : g r = ((i * (i + 1) : ℕ) : ℂ) / ((r : ℂ) + a) ^ (i + 2) := by
      simp [g, dslope_same, Complex.deriv_sin]
    rw [hgr] at hrect
    have hcongr {z : ℂ} (hz : z ≠ r) : h z = g z / (z - r) := by
      have hw : (π : ℂ) * (z - r) ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (sub_ne_zero.mpr hz)
      have hcos : Complex.cos ((π : ℂ) * z) = (-1 : ℂ) ^ r * Complex.cos ((π : ℂ) * (z - r)) := by
        rw [show z = (r : ℂ) + (z - r) by ring, cos_add_nat_pi]; ring_nf
      have hsin : Complex.sin ((π : ℂ) * z) = (-1 : ℂ) ^ r * Complex.sin ((π : ℂ) * (z - r)) := by
        rw [show z = (r : ℂ) + (z - r) by ring, sin_add_nat_pi]; ring_nf
      dsimp [h, g]
      rw [dslope_of_ne _ hw, slope_def_field, Complex.sin_zero, sub_zero, sub_zero, hcos, hsin]
      have hne1 : (-1 : ℂ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
      by_cases hs : Complex.sin ((π : ℂ) * (z - r)) = 0
      · simp [hs]
      · field_simp [sub_ne_zero.mpr hz, ofReal_ne_zero.mpr Real.pi_ne_zero, hne1, hs]
    rw [← hrect]; unfold rectInt
    congr 1
    · congr 1
      · congr 1
        · exact intervalIntegral.integral_congr fun x _ ↦ hcongr fun h0 ↦ by have := congrArg im h0; simp at this; linarith
        · exact intervalIntegral.integral_congr fun x _ ↦ hcongr fun h0 ↦ by have := congrArg im h0; simp at this; linarith
      · congr 1; exact intervalIntegral.integral_congr fun y _ ↦ hcongr fun h0 ↦ by have := congrArg re h0; simp at this
    · congr 1; exact intervalIntegral.integral_congr fun y _ ↦ hcongr fun h0 ↦ by have := congrArg re h0; simp at this
  have hsum_rect (N : ℕ) (R : ℝ) (hR : 1 ≤ R) :
      rectInt h (1 / 2) ((N : ℝ) + 1 / 2) (-R) R =
        2 * π * I * ∑ r ∈ Icc 1 N, ((i * (i + 1) : ℕ) : ℂ) / ((r : ℂ) + a) ^ (i + 2) := by
    induction N with
    | zero => simp [rectInt]
    | succ N ih =>
      have hcont_hor (y : ℝ) (hy : 1 ≤ |y|) : ContinuousOn (fun x : ℝ ↦ h ((x : ℂ) + y * I)) (Icc (1 / 2) ((N + 1 : ℕ) + 1 / 2)) := by
        intro x hx
        have hza : (x : ℂ) + y * I + a ≠ 0 := fun h0 ↦ by have := congrArg im h0; simp at this; rw [this, abs_zero] at hy; linarith
        have hsin : Complex.sin ((π : ℂ) * ((x : ℂ) + y * I)) ≠ 0 := by
          intro h0; rw [Complex.sin_eq_zero_iff] at h0; rcases h0 with ⟨k, hk⟩
          have hk' : (x : ℂ) + y * I = k := mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) (by rw [hk]; ring)
          have := congrArg im hk'; simp at this; rw [this, abs_zero] at hy; linarith
        exact (((continuousAt_const.div (((continuous_ofReal.continuousAt.add continuousAt_const).add continuousAt_const).pow _) (pow_ne_zero _ hza)).mul
          (((continuousAt_const.mul (Complex.continuous_cos.continuousAt.comp (continuousAt_const.mul (continuous_ofReal.continuousAt.add continuousAt_const))))).div
            (Complex.continuous_sin.continuousAt.comp (continuousAt_const.mul (continuous_ofReal.continuousAt.add continuousAt_const))) hsin))).continuousWithinAt
      have hadd_hor (y : ℝ) (hy : 1 ≤ |y|) :
          (∫ x in (1 / 2 : ℝ)..((N : ℝ) + 1 / 2), h (x + y * I)) +
            (∫ x in ((N : ℝ) + 1 / 2)..(((N + 1 : ℕ) : ℝ) + 1 / 2), h (x + y * I)) =
          ∫ x in (1 / 2 : ℝ)..(((N + 1 : ℕ) : ℝ) + 1 / 2), h (x + y * I) :=
        intervalIntegral.integral_add_adjacent_intervals
          (((hcont_hor y hy).mono (Icc_subset_Icc le_rfl (by push_cast; linarith))).intervalIntegrable_of_Icc (by linarith [Nat.cast_nonneg (α := ℝ) N]))
          (((hcont_hor y hy).mono (Icc_subset_Icc (by linarith [Nat.cast_nonneg (α := ℝ) N]) le_rfl)).intervalIntegrable_of_Icc (by push_cast; linarith))
      have hc := hcell (N + 1) (by omega) R hR
      rw [show ((N + 1 : ℕ) : ℝ) - 1 / 2 = (N : ℝ) + 1 / 2 by push_cast; ring] at hc
      rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1), mul_add, ← ih, ← hc]
      unfold rectInt
      linear_combination -hadd_hor (-R) (by rw [abs_neg, abs_of_pos (by linarith)]; exact hR) +
        hadd_hor R (by rw [abs_of_pos (by linarith)]; exact hR)
  have hhor_zero (N : ℕ) (sgn : ℝ) (hsgn : |sgn| = 1) :
      Tendsto (fun R : ℝ ↦ ∫ x in (1 / 2 : ℝ)..((N : ℝ) + 1 / 2), h (x + ((sgn * R : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun R : ℝ ↦ ((i * (i + 1) : ℕ) : ℝ) * (2 * π) * N / R ^ (i + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : i + 2 ≠ 0))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ((i * (i + 1) : ℕ) : ℝ) * (2 * π) / R ^ (i + 2)) fun x _ ↦ ?_).trans_eq
      (by rw [show (N : ℝ) + 1 / 2 - 1 / 2 = N by ring, abs_of_nonneg (Nat.cast_nonneg N)]; ring)
    have hsy : |sgn * R| = R := by rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)]
    have hcot : ‖Complex.cos ((π : ℂ) * ((x : ℂ) + (sgn * R : ℝ) * I)) / Complex.sin ((π : ℂ) * ((x : ℂ) + (sgn * R : ℝ) * I))‖ ≤ 2 :=
      cot_bound_hor (by rw [hsy]; exact hR)
    have hnorm : R ≤ ‖(x : ℂ) + (sgn * R : ℝ) * I + a‖ := by
      have := abs_im_le_norm ((x : ℂ) + (sgn * R : ℝ) * I + a)
      simpa [hsy] using this
    dsimp [h]
    rw [mul_div_assoc (π : ℂ), norm_mul, norm_div, Complex.norm_natCast, norm_pow, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc (((i * (i + 1) : ℕ) : ℝ) / ‖(x : ℂ) + (sgn * R : ℝ) * I + a‖ ^ (i + 2)) * (π * ‖_‖)
        ≤ (((i * (i + 1) : ℕ) : ℝ) / R ^ (i + 2)) * (π * 2) :=
          mul_le_mul (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (pow_le_pow_left₀ (by linarith) hnorm _))
            (mul_le_mul_of_nonneg_left hcot Real.pi_pos.le) (by positivity) (by positivity)
      _ = _ := by ring
  have hver_int (M : ℕ) : Integrable (fun y : ℝ ↦ h ((M : ℂ) + 1 / 2 + y * I)) := by
    have hc : 0 < (M : ℝ) + 1 / 2 + a := by positivity
    have hcont : Continuous (fun y : ℝ ↦ h ((M : ℂ) + 1 / 2 + y * I)) := by
      unfold h
      have hza (y : ℝ) : (M : ℂ) + 1 / 2 + y * I + a ≠ 0 := fun h0 ↦ by have := congrArg re h0; simp at this; linarith
      have hsin (y : ℝ) : Complex.sin ((π : ℂ) * ((M : ℂ) + 1 / 2 + y * I)) ≠ 0 := by
        rw [add_assoc, sin_add_nat_pi, sin_half_add_mul_I]
        exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ofReal_ne_zero.mpr (Real.cosh_pos _).ne')
      exact (continuous_const.div (((by fun_prop : Continuous fun y : ℝ ↦ (M : ℂ) + 1 / 2 + y * I + a).pow _)) fun y ↦ pow_ne_zero _ (hza y)).mul
        ((continuous_const.mul (Complex.continuous_cos.comp (by fun_prop))).div (Complex.continuous_sin.comp (by fun_prop)) hsin)
    refine ((integrable_inv_pow_add_sq hc (show 2 ≤ i + 2 by omega)).const_mul (((i * (i + 1) : ℕ) : ℝ) * π)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    have hcot : ‖Complex.cos ((π : ℂ) * ((M : ℂ) + 1 / 2 + y * I)) / Complex.sin ((π : ℂ) * ((M : ℂ) + 1 / 2 + y * I))‖ ≤ 1 := by
      rw [add_assoc, cos_add_nat_pi, sin_add_nat_pi, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]
      exact cot_bound_half y
    have hzeq : (M : ℂ) + 1 / 2 + y * I + a = (((M : ℝ) + 1 / 2 + a : ℝ) : ℂ) + y * I := by push_cast; ring
    dsimp [h]
    rw [mul_div_assoc (π : ℂ), norm_mul, norm_div, Complex.norm_natCast, norm_pow, hzeq, ← norm_add_mul_I_ge hc,
      norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity),
      show -(1 / 2 * ((i + 2 : ℕ) : ℝ)) = -((i + 2 : ℕ) : ℝ) / 2 by ring]
    calc (((i * (i + 1) : ℕ) : ℝ) * (((M : ℝ) + 1 / 2 + a) ^ 2 + y ^ 2) ^ (-((i + 2 : ℕ) : ℝ) / 2)) * (π * ‖_‖)
        ≤ (((i * (i + 1) : ℕ) : ℝ) * (((M : ℝ) + 1 / 2 + a) ^ 2 + y ^ 2) ^ (-((i + 2 : ℕ) : ℝ) / 2)) * (π * 1) := by
          gcongr
      _ = _ := by ring
  have hN_eq (N : ℕ) :
      I * (∫ y : ℝ, h ((N : ℂ) + 1 / 2 + y * I)) - I * (∫ y : ℝ, h ((1 / 2 : ℂ) + y * I)) =
        2 * π * I * ∑ r ∈ Icc 1 N, ((i * (i + 1) : ℕ) : ℂ) / ((r : ℂ) + a) ^ (i + 2) := by
    have hL : Tendsto (fun R : ℝ ↦ rectInt h (1 / 2) ((N : ℝ) + 1 / 2) (-R) R) atTop
        (𝓝 (I * (∫ y : ℝ, h ((N : ℂ) + 1 / 2 + y * I)) - I * (∫ y : ℝ, h ((1 / 2 : ℂ) + y * I)))) := by
      have h1 : Tendsto (fun R : ℝ ↦ ∫ x in (1 / 2 : ℝ)..((N : ℝ) + 1 / 2), h (x + ((-R : ℝ) : ℂ) * I)) atTop (𝓝 0) :=
        (hhor_zero N (-1) (by norm_num)).congr (fun R ↦ by simp)
      have h2 : Tendsto (fun R : ℝ ↦ ∫ x in (1 / 2 : ℝ)..((N : ℝ) + 1 / 2), h (x + (R : ℂ) * I)) atTop (𝓝 0) :=
        (hhor_zero N 1 (by norm_num)).congr (fun R ↦ by simp)
      have h3 : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, h (((N : ℝ) + 1 / 2 : ℝ) + y * I)) atTop (𝓝 (∫ y : ℝ, h ((N : ℂ) + 1 / 2 + y * I))) :=
        (intervalIntegral_tendsto_integral (hver_int N) tendsto_neg_atTop_atBot tendsto_id).congr (fun R ↦ by simp)
      have h4 : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, h (((1 / 2 : ℝ) : ℂ) + y * I)) atTop (𝓝 (∫ y : ℝ, h ((1 / 2 : ℂ) + y * I))) :=
        (intervalIntegral_tendsto_integral (by simpa using hver_int 0) tendsto_neg_atTop_atBot tendsto_id).congr (fun R ↦ by simp)
      simpa [rectInt] using ((h1.sub h2).add (h3.const_mul I)).sub (h4.const_mul I)
    have hR_const : Tendsto (fun R : ℝ ↦ rectInt h (1 / 2) ((N : ℝ) + 1 / 2) (-R) R) atTop
        (𝓝 (2 * π * I * ∑ r ∈ Icc 1 N, ((i * (i + 1) : ℕ) : ℂ) / ((r : ℂ) + a) ^ (i + 2))) :=
      tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR; exact (hsum_rect N R hR).symm)
    exact tendsto_nhds_unique hL hR_const
  have hright_zero : Tendsto (fun N : ℕ ↦ ∫ y : ℝ, h ((N : ℂ) + 1 / 2 + y * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun N : ℕ ↦ (((i * (i + 1) : ℕ) : ℝ) * π * ∫ y : ℝ, (1 + y ^ 2)⁻¹) / ((N : ℝ) + 1 / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine (norm_integral_le_integral_norm _).trans ?_
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hle : ∀ y : ℝ, ‖h ((N : ℂ) + 1 / 2 + y * I)‖ ≤
        (((i * (i + 1) : ℕ) : ℝ) * π / ((N : ℝ) + 1 / 2)) * (1 + y ^ 2)⁻¹ := fun y ↦ by
      have hcot : ‖Complex.cos ((π : ℂ) * ((N : ℂ) + 1 / 2 + y * I)) / Complex.sin ((π : ℂ) * ((N : ℂ) + 1 / 2 + y * I))‖ ≤ 1 := by
        rw [add_assoc, cos_add_nat_pi, sin_add_nat_pi, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]
        exact cot_bound_half y
      have hzeq : (N : ℂ) + 1 / 2 + y * I + a = (((N : ℝ) + 1 / 2 + a : ℝ) : ℂ) + y * I := by push_cast; ring
      have hnsq : ‖(N : ℂ) + 1 / 2 + y * I + a‖ ^ 2 = ((N : ℝ) + 1 / 2 + a) ^ 2 + y ^ 2 := by
        rw [hzeq, ← norm_add_mul_I_ge (by linarith), Real.sq_sqrt (by positivity)]
      have hge1 : (N : ℝ) + 1 / 2 ≤ ‖(N : ℂ) + 1 / 2 + y * I + a‖ := by
        have hre : ((N : ℂ) + 1 / 2 + y * I + a).re = (N : ℝ) + 1 / 2 + a := by simp
        have := abs_re_le_norm ((N : ℂ) + 1 / 2 + y * I + a)
        rw [hre, abs_of_pos (by linarith)] at this; linarith
      have hge_one : 1 ≤ ‖(N : ℂ) + 1 / 2 + y * I + a‖ := by linarith
      have hpow : ((N : ℝ) + 1 / 2) * (1 + y ^ 2) ≤ ‖(N : ℂ) + 1 / 2 + y * I + a‖ ^ (i + 2) := by
        rw [pow_add]
        have hi1 : (N : ℝ) + 1 / 2 ≤ ‖(N : ℂ) + 1 / 2 + y * I + a‖ ^ i := hge1.trans (le_self_pow₀ hge_one (by omega))
        have hsq1 : 1 + y ^ 2 ≤ ‖(N : ℂ) + 1 / 2 + y * I + a‖ ^ 2 := by rw [hnsq]; nlinarith
        exact mul_le_mul hi1 hsq1 (by positivity) (by positivity)
      dsimp [h]
      rw [mul_div_assoc (π : ℂ), norm_mul, norm_div, Complex.norm_natCast, norm_pow, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      calc (((i * (i + 1) : ℕ) : ℝ) / ‖(N : ℂ) + 1 / 2 + y * I + a‖ ^ (i + 2)) * (π * ‖_‖)
          ≤ (((i * (i + 1) : ℕ) : ℝ) / (((N : ℝ) + 1 / 2) * (1 + y ^ 2))) * (π * 1) :=
            mul_le_mul (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow)
              (mul_le_mul_of_nonneg_left hcot Real.pi_pos.le) (by positivity) (by positivity)
        _ = (((i * (i + 1) : ℕ) : ℝ) * π / ((N : ℝ) + 1 / 2)) * (1 + y ^ 2)⁻¹ := by
            have h1 : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
            have h2 : (0 : ℝ) < 1 + y ^ 2 := by positivity
            field_simp [h1.ne', h2.ne']
    refine (integral_mono (hver_int N).norm (integrable_inv_one_add_sq.const_mul _) hle).trans_eq ?_
    rw [integral_const_mul]; ring
  have hsum_summable : Summable (fun t : ℕ ↦ ((i * (i + 1) : ℕ) : ℂ) / ((t + 1 : ℕ) + (a : ℂ)) ^ (i + 2)) := by
    have h1 : Summable (fun t : ℕ ↦ (((i * (i + 1) : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) ^ (i + 2))) := by
      have hp : Summable (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ) ^ (i + 2)) := by
        simp [show 1 < i + 2 by omega]
      exact (hp.comp_injective Nat.succ_injective).mul_left _ |>.congr fun t ↦ by dsimp [Function.comp]; ring
    refine Summable.of_norm_bounded h1 fun t ↦ ?_
    rw [norm_div, Complex.norm_natCast, norm_pow]
    have hge : ((t + 1 : ℕ) : ℝ) ≤ ‖((t + 1 : ℕ) : ℂ) + a‖ := by
      have := abs_re_le_norm (((t + 1 : ℕ) : ℂ) + a)
      have hre : (((t + 1 : ℕ) : ℂ) + a).re = ((t + 1 : ℕ) : ℝ) + a := by simp
      rw [hre, abs_of_pos (by positivity)] at this; linarith
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (pow_le_pow_left₀ (by positivity) hge _)
  have hLHS : Tendsto (fun N : ℕ ↦ I * (∫ y : ℝ, h ((N : ℂ) + 1 / 2 + y * I)) - I * (∫ y : ℝ, h ((1 / 2 : ℂ) + y * I)))
      atTop (𝓝 (-I * (∫ y : ℝ, h ((1 / 2 : ℂ) + y * I)))) := by
    simpa using (hright_zero.const_mul I).sub tendsto_const_nhds
  have hRHS : Tendsto (fun N : ℕ ↦ 2 * π * I * ∑ r ∈ Icc 1 N, ((i * (i + 1) : ℕ) : ℂ) / ((r : ℂ) + a) ^ (i + 2))
      atTop (𝓝 (2 * π * I * ∑' t : ℕ, ((i * (i + 1) : ℕ) : ℂ) / ((t + 1 : ℕ) + (a : ℂ)) ^ (i + 2))) := by
    have ht := hsum_summable.hasSum.tendsto_sum_nat.const_mul (2 * (π : ℂ) * I)
    refine ht.congr fun N ↦ ?_; congr 1
    refine Finset.sum_nbij (fun t ↦ t + 1)
      (fun t ht ↦ mem_Icc.mpr ⟨by omega, by have := mem_range.mp ht; omega⟩)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega)
      (fun r hr ↦ ⟨r - 1, mem_range.mpr (by have := mem_Icc.mp hr; omega), by dsimp only; have := mem_Icc.mp hr; omega⟩)
      (fun _ _ ↦ rfl)
  have hfin := tendsto_nhds_unique (hLHS.congr fun N ↦ hN_eq N) hRHS
  apply mul_left_cancel₀ (show -I ≠ 0 by simp)
  dsimp [h] at hfin; rw [hfin]; ring

theorem vertical_cot_integral
    (hrect_div : ∀ {f : ℂ → ℂ} {z₀ : ℂ} {a b c d : ℝ},
      a < z₀.re → z₀.re < b → c < z₀.im → z₀.im < d →
      DifferentiableOn ℂ f (Icc a b ×ℂ Icc c d) →
      rectInt (fun z ↦ f z / (z - z₀)) a b c d = 2 * π * I * f z₀)
    (i : ℕ) (hi : 1 ≤ i) (M m : ℕ) (hm : 0 < m) :
    Integrable (fun y : ℝ ↦ (((M : ℂ) + 1 / 2 + y * I) + m)⁻¹ ^ i * cotK ((M : ℂ) + 1 / 2 + y * I)) ∧
    (∫ y : ℝ, (((M : ℂ) + 1 / 2 + y * I) + m)⁻¹ ^ i * cotK ((M : ℂ) + 1 / 2 + y * I)) =
      -2 * (π : ℂ) * ∑' t : ℕ, ((i * (i + 1) : ℕ) : ℂ) / (((M + t + 1 : ℕ) : ℂ) + m) ^ (i + 2) := by
  have ha : (0 : ℝ) < (M + m : ℕ) := Nat.cast_pos.mpr (by omega)
  have hibp := ibp_cotK i hi ha
  have hpole := cot_pole_integral hrect_div i hi ha
  have hfn (y : ℝ) : (((M : ℂ) + 1 / 2 + y * I) + m)⁻¹ ^ i * cotK ((M : ℂ) + 1 / 2 + y * I) =
      (((1 / 2 : ℂ) + y * I) + ((M + m : ℕ) : ℝ))⁻¹ ^ i * cotK ((1 / 2 : ℂ) + y * I) := by
    rw [show (M : ℂ) + 1 / 2 + y * I = (M : ℂ) + ((1 / 2 : ℂ) + y * I) by ring, cotK_add_nat]
    congr 2; push_cast; ring
  simp_rw [hfn]
  refine ⟨hibp.1, hibp.2.trans (hpole.trans ?_)⟩
  congr 1; apply tsum_congr; intro t; congr 2; push_cast; ring

end Sec3

namespace Sec4

open scoped BigOperators Real
open Finset Filter Topology Complex Polynomial MeasureTheory

noncomputable def phi0 (x y : ℝ) : ℤ :=
  3 * ⌊y⌋ - 3 * ⌊y - 27 * x⌋ + 3 * ⌊91 * x - y⌋ - 3 * ⌊64 * x - y⌋ - 6 * ⌊27 * x⌋ +
    ∑ u ∈ Icc (1 : ℕ) 10, (⌊((35 - 2 * u : ℕ) : ℝ) * x⌋ - ⌊y - ((28 + u : ℕ) : ℝ) * x⌋ - ⌊((63 - u : ℕ) : ℝ) * x - y⌋)

noncomputable def cotK (z : ℂ) : ℂ :=
  2 * (π : ℂ) ^ 3 * Complex.cos ((π : ℂ) * z) / Complex.sin ((π : ℂ) * z) ^ 3

noncomputable def invLin (a : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun d ↦ (-1 : ℚ) ^ d / a ^ (d + 1)

lemma coeff_invLin (a : ℚ) (d : ℕ) : PowerSeries.coeff d (invLin a) = (-1 : ℚ) ^ d / a ^ (d + 1) := by
  simp [invLin]

lemma mul_invLin {a : ℚ} (ha : a ≠ 0) : (PowerSeries.X + PowerSeries.C a) * invLin a = 1 := by
  ext d
  rw [add_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
  cases d with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, zero_add, coeff_invLin]; simp [ha]
  | succ d =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_invLin, coeff_invLin]
    simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ]
    field_simp [ha]; ring

noncomputable def negPS (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun d ↦ (-1 : ℚ) ^ d * PowerSeries.coeff d f

lemma coeff_negPS (f : PowerSeries ℚ) (d : ℕ) :
    PowerSeries.coeff d (negPS f) = (-1 : ℚ) ^ d * PowerSeries.coeff d f := by
  simp [negPS]

lemma negPS_mul (f g : PowerSeries ℚ) : negPS (f * g) = negPS f * negPS g := by
  ext d
  simp only [coeff_negPS, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpd : p.1 + p.2 = d := by simpa using hp
  rw [← hpd, pow_add]; ring

lemma negPS_one : negPS 1 = 1 := by
  ext d; rw [coeff_negPS, PowerSeries.coeff_one]; split_ifs with h <;> simp [h]

lemma negPS_pow (f : PowerSeries ℚ) (k : ℕ) : negPS (f ^ k) = (negPS f) ^ k := by
  induction k with
  | zero => simp [negPS_one]
  | succ k ih => rw [pow_succ, pow_succ, negPS_mul, ih]

lemma negPS_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ) :
    negPS (∏ i ∈ s, f i) = ∏ i ∈ s, negPS (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [negPS_one]
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, negPS_mul, ih]

lemma negPS_coe_poly (p : Polynomial ℚ) :
    negPS (p : PowerSeries ℚ) = ((p.comp (-Polynomial.X) : Polynomial ℚ) : PowerSeries ℚ) := by
  ext d
  rw [coeff_negPS, Polynomial.coeff_coe, Polynomial.coeff_coe]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp,
      show (-Polynomial.X : Polynomial ℚ) ^ n = Polynomial.C ((-1 : ℚ) ^ n) * Polynomial.X ^ n by
        rw [neg_eq_neg_one_mul, mul_pow, ← map_one Polynomial.C, ← map_neg, ← map_pow],
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    split_ifs with h1 h2 <;> [simp [h1, mul_comm]; omega; omega; simp]

lemma coe_poly_pow (p : Polynomial ℚ) (k : ℕ) : ((p ^ k : Polynomial ℚ) : PowerSeries ℚ) = (p : PowerSeries ℚ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Polynomial.coe_mul, ih]

lemma coe_poly_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    ((∏ i ∈ s, f i : Polynomial ℚ) : PowerSeries ℚ) = ∏ i ∈ s, (f i : PowerSeries ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, Polynomial.coe_mul, ih]

lemma coe_poly_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    ((∑ i ∈ s, f i : Polynomial ℚ) : PowerSeries ℚ) = ∑ i ∈ s, (f i : PowerSeries ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Polynomial.coe_add, ih]

def DenInt (D k : ℕ) (f : PowerSeries ℚ) : Prop :=
  ∀ d, ∃ z : ℤ, (D : ℚ) ^ (d + k) * PowerSeries.coeff d f = z

lemma DenInt.mono {D₁ D₂ k₁ k₂ : ℕ} {f : PowerSeries ℚ}
    (hD : D₁ ∣ D₂) (hk : k₁ ≤ k₂) (hf : DenInt D₁ k₁ f) : DenInt D₂ k₂ f := by
  obtain ⟨c, rfl⟩ := hD
  intro d; obtain ⟨z, hz⟩ := hf d
  refine ⟨(D₁ : ℤ) ^ (k₂ - k₁) * (c : ℤ) ^ (d + k₂) * z, ?_⟩
  push_cast; rw [← hz, mul_pow, show d + k₂ = (d + k₁) + (k₂ - k₁) by omega, pow_add]; ring

lemma DenInt.zero (D k : ℕ) : DenInt D k 0 := fun _ ↦ ⟨0, by simp⟩
lemma DenInt.one (D : ℕ) : DenInt D 0 1 := fun d ↦ by
  rw [PowerSeries.coeff_one]; split_ifs with h <;> [exact ⟨1, by simp [h]⟩; exact ⟨0, by simp⟩]
lemma DenInt.C_int (D : ℕ) (z : ℤ) : DenInt D 0 (PowerSeries.C (z : ℚ)) := fun d ↦ by
  rw [PowerSeries.coeff_C]; split_ifs with h <;> [exact ⟨z, by simp [h]⟩; exact ⟨0, by simp⟩]
lemma DenInt.X (D : ℕ) : DenInt D 0 PowerSeries.X := fun d ↦ by
  rw [PowerSeries.coeff_X]; split_ifs with h <;> [exact ⟨D, by simp [h]⟩; exact ⟨0, by simp⟩]

lemma DenInt.add {D k : ℕ} {f g : PowerSeries ℚ} (hf : DenInt D k f) (hg : DenInt D k g) :
    DenInt D k (f + g) := fun d ↦ by
  obtain ⟨z1, h1⟩ := hf d; obtain ⟨z2, h2⟩ := hg d
  exact ⟨z1 + z2, by rw [map_add, mul_add, h1, h2]; push_cast; ring⟩

lemma DenInt.sum {ι : Type*} {s : Finset ι} {D k : ℕ} {f : ι → PowerSeries ℚ}
    (hf : ∀ i ∈ s, DenInt D k (f i)) : DenInt D k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DenInt.zero D k
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

lemma DenInt.mul {D k₁ k₂ : ℕ} {f g : PowerSeries ℚ} (hf : DenInt D k₁ f) (hg : DenInt D k₂ g) :
    DenInt D (k₁ + k₂) (f * g) := fun d ↦ by
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  have hterm : ∀ p ∈ antidiagonal d, ∃ z : ℤ,
      (D : ℚ) ^ (d + (k₁ + k₂)) * (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) = z := fun p hp ↦ by
    obtain ⟨z1, h1⟩ := hf p.1; obtain ⟨z2, h2⟩ := hg p.2
    refine ⟨z1 * z2, ?_⟩
    push_cast; rw [← h1, ← h2]
    have hd : d + (k₁ + k₂) = (p.1 + k₁) + (p.2 + k₂) := by have := mem_antidiagonal.mp hp; omega
    rw [hd, pow_add]; ring
  choose z hz using hterm
  refine ⟨∑ p ∈ (antidiagonal d).attach, z p.1 p.2, ?_⟩
  rw [← Finset.sum_attach (antidiagonal d), Int.cast_sum]
  exact Finset.sum_congr rfl fun p _ ↦ hz p.1 p.2

lemma DenInt.pow {D k : ℕ} {f : PowerSeries ℚ} (hf : DenInt D k f) (m : ℕ) :
    DenInt D (m * k) (f ^ m) := by
  induction m with
  | zero => simpa using DenInt.one D
  | succ m ih =>
    rw [pow_succ, show (m + 1) * k = m * k + k by ring]
    exact ih.mul hf

lemma DenInt.prod {ι : Type*} {s : Finset ι} {D : ℕ} {k : ι → ℕ} {f : ι → PowerSeries ℚ}
    (hf : ∀ i ∈ s, DenInt D (k i) (f i)) : DenInt D (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DenInt.one D
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

lemma DenInt.negPS {D k : ℕ} {f : PowerSeries ℚ} (hf : DenInt D k f) : DenInt D k (negPS f) := fun d ↦ by
  obtain ⟨z, hz⟩ := hf d
  exact ⟨(-1) ^ d * z, by rw [coeff_negPS]; push_cast; rw [← hz]; ring⟩

lemma DenInt.invLin_one {D : ℕ} {a : ℤ} (ha : a ≠ 0) (hdvd : a.natAbs ∣ D) :
    DenInt D 1 (invLin (a : ℚ)) := fun d ↦ by
  obtain ⟨c, hc⟩ := Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr hdvd)
  refine ⟨(-1 : ℤ) ^ d * c ^ (d + 1), ?_⟩
  have hD : (D : ℚ) = (a : ℚ) * (c : ℚ) := by exact_mod_cast hc
  have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [coeff_invLin, hD, mul_pow]; push_cast; field_simp [haq]

lemma DenInt.X_mul_invLin {D : ℕ} {a : ℤ} (ha : a ≠ 0) (hdvd : a.natAbs ∣ D) :
    DenInt D 0 (PowerSeries.X * invLin (a : ℚ)) := fun d ↦ by
  cases d with
  | zero => exact ⟨0, by simp [PowerSeries.coeff_zero_X_mul]⟩
  | succ d =>
    rw [PowerSeries.coeff_succ_X_mul]
    simpa [Nat.succ_eq_add_one] using (DenInt.invLin_one ha hdvd) d

lemma DenInt.inv_nat_mul_X {D m : ℕ} (hm : 0 < m) (hdvd : m ∣ D) :
    DenInt D 0 (PowerSeries.C ((m : ℚ)⁻¹) * PowerSeries.X) := fun d ↦ by
  obtain ⟨c, rfl⟩ := hdvd
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs with h
  · subst h; refine ⟨c, ?_⟩; have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'; push_cast; field_simp [hmq]
  · exact ⟨0, by simp⟩

lemma lcmUpto_dvd_of_le {a b : ℕ} (h : a ≤ b) : Nat.lcmUpto a ∣ Nat.lcmUpto b := by
  unfold Nat.lcmUpto
  exact Finset.lcm_dvd fun x hx ↦ Finset.dvd_lcm (Icc_subset_Icc_right h hx)

lemma dvd_lcmUpto_of_le {k N : ℕ} (hk0 : 0 < k) (hkN : k ≤ N) : k ∣ Nat.lcmUpto N := by
  unfold Nat.lcmUpto
  exact Finset.dvd_lcm (mem_Icc.mpr ⟨hk0, hkN⟩)

noncomputable def fallPoly (a N : ℕ) : Polynomial ℚ :=
  Polynomial.C ((N.factorial : ℚ)⁻¹) * ∏ r ∈ range N, (Polynomial.X + Polynomial.C ((a + r : ℕ) : ℚ))

lemma fallPoly_succ (a N : ℕ) :
    fallPoly a (N + 1) = Polynomial.C (((N + 1 : ℕ) : ℚ)⁻¹) * (Polynomial.X + Polynomial.C ((a + N : ℕ) : ℚ)) * fallPoly a N := by
  unfold fallPoly
  rw [prod_range_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv, map_mul]
  ring

lemma fallPoly_chu (a N : ℕ) (ha : 1 ≤ a) :
    fallPoly a N = ∑ r ∈ range (N + 1),
      Polynomial.C ((Nat.choose (a - 1 + N - r) (N - r) : ℕ) : ℚ) * fallPoly 0 r := by
  induction N with
  | zero => simp [fallPoly]
  | succ N ih =>
    rw [fallPoly_succ, ih, Finset.mul_sum]
    have hsplit : ∀ r ∈ range (N + 1),
        Polynomial.C (((N + 1 : ℕ) : ℚ)⁻¹) * (Polynomial.X + Polynomial.C ((a + N : ℕ) : ℚ)) *
          (Polynomial.C ((Nat.choose (a - 1 + N - r) (N - r) : ℕ) : ℚ) * fallPoly 0 r) =
        Polynomial.C (((N + 1 : ℕ) : ℚ)⁻¹ * ((r + 1 : ℕ) : ℚ) * (Nat.choose (a - 1 + N - r) (N - r) : ℕ)) * fallPoly 0 (r + 1) +
        Polynomial.C (((N + 1 : ℕ) : ℚ)⁻¹ * ((a + N - r : ℕ) : ℚ) * (Nat.choose (a - 1 + N - r) (N - r) : ℕ)) * fallPoly 0 r := by
      intro r hr
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have hlin : Polynomial.X + Polynomial.C ((a + N : ℕ) : ℚ) =
          (Polynomial.X + Polynomial.C (r : ℚ)) + Polynomial.C ((a + N - r : ℕ) : ℚ) := by
        rw [add_assoc, ← map_add]; congr 2; exact_mod_cast (by omega : a + N = r + (a + N - r))
      have hstep : (Polynomial.X + Polynomial.C (r : ℚ)) * fallPoly 0 r = Polynomial.C ((r + 1 : ℕ) : ℚ) * fallPoly 0 (r + 1) := by
        rw [fallPoly_succ]; simp only [zero_add, ← mul_assoc, ← map_mul]
        have hr1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
        rw [mul_inv_cancel₀ hr1, map_one, one_mul]
      rw [hlin, mul_add, add_mul,
        show Polynomial.C (((N + 1 : ℕ) : ℚ)⁻¹) * (Polynomial.X + Polynomial.C (r : ℚ)) *
          (Polynomial.C ((Nat.choose (a - 1 + N - r) (N - r) : ℕ) : ℚ) * fallPoly 0 r) =
          Polynomial.C (((N + 1 : ℕ) : ℚ)⁻¹) * Polynomial.C ((Nat.choose (a - 1 + N - r) (N - r) : ℕ) : ℚ) *
          ((Polynomial.X + Polynomial.C (r : ℚ)) * fallPoly 0 r) by ring, hstep]
      simp only [map_mul]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have h1 : ∑ r ∈ range (N + 1), Polynomial.C (((N + 1 : ℕ) : ℚ)⁻¹ * ((r + 1 : ℕ) : ℚ) * (Nat.choose (a - 1 + N - r) (N - r) : ℕ)) * fallPoly 0 (r + 1) =
        ∑ r ∈ range (N + 2), Polynomial.C (if r = 0 then 0 else ((N + 1 : ℕ) : ℚ)⁻¹ * (r : ℚ) * (Nat.choose (a + N - r) (N + 1 - r) : ℕ)) * fallPoly 0 r := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, map_zero, zero_mul, add_zero, Nat.succ_ne_zero]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have he1 : a + N - (r + 1) = a - 1 + N - r := by omega
      have he2 : N + 1 - (r + 1) = N - r := by omega
      rw [he1, he2]
    have h2 : ∑ r ∈ range (N + 1), Polynomial.C (((N + 1 : ℕ) : ℚ)⁻¹ * ((a + N - r : ℕ) : ℚ) * (Nat.choose (a - 1 + N - r) (N - r) : ℕ)) * fallPoly 0 r =
        ∑ r ∈ range (N + 2), Polynomial.C (if r = N + 1 then 0 else ((N + 1 : ℕ) : ℚ)⁻¹ * ((a + N - r : ℕ) : ℚ) * (Nat.choose (a - 1 + N - r) (N - r) : ℕ)) * fallPoly 0 r := by
      symm
      rw [Finset.sum_range_succ]; simp only [↓reduceIte, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [if_neg (ne_of_lt (mem_range.mp hr))]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [← add_mul, ← map_add]
    congr 2
    have hrle : r ≤ N + 1 := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hN1 : ((N + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    by_cases h0 : r = 0
    · subst h0
      have hne0 : (0 : ℕ) ≠ N + 1 := Nat.zero_ne_add_one N
      simp only [↓reduceIte, hne0, zero_add, Nat.sub_zero]
      have hid : (a + N) * Nat.choose (a - 1 + N) N = (N + 1) * Nat.choose (a + N) (N + 1) := by
        have := Nat.add_one_mul_choose_eq (a - 1 + N) N
        rw [show a - 1 + N + 1 = a + N by omega] at this
        linarith
      have hidq : ((a + N : ℕ) : ℚ) * (Nat.choose (a - 1 + N) N : ℕ) = ((N + 1 : ℕ) : ℚ) * (Nat.choose (a + N) (N + 1) : ℕ) := by
        exact_mod_cast hid
      rw [show a - 1 + (N + 1) = a + N by omega]
      rw [mul_assoc, hidq]; field_simp [hN1]
    · by_cases htop : r = N + 1
      · subst htop
        simp only [h0, ↓reduceIte, add_zero, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
        field_simp [hN1]
      · simp only [h0, htop, ↓reduceIte]
        have hrN : r ≤ N := by omega
        have hid : (a + N - r) * Nat.choose (a - 1 + N - r) (N - r) = (N + 1 - r) * Nat.choose (a + N - r) (N + 1 - r) := by
          have := Nat.add_one_mul_choose_eq (a - 1 + N - r) (N - r)
          rw [show a - 1 + N - r + 1 = a + N - r by omega, show N - r + 1 = N + 1 - r by omega] at this
          linarith
        have hidq : ((a + N - r : ℕ) : ℚ) * (Nat.choose (a - 1 + N - r) (N - r) : ℕ) =
            ((N + 1 - r : ℕ) : ℚ) * (Nat.choose (a + N - r) (N + 1 - r) : ℕ) := by exact_mod_cast hid
        have hsumr : (r : ℚ) + ((N + 1 - r : ℕ) : ℚ) = ((N + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : r + (N + 1 - r) = N + 1)
        rw [show a - 1 + (N + 1) - r = a + N - r by omega]
        calc ((N + 1 : ℕ) : ℚ)⁻¹ * (r : ℚ) * (Nat.choose (a + N - r) (N + 1 - r) : ℕ) +
              ((N + 1 : ℕ) : ℚ)⁻¹ * ((a + N - r : ℕ) : ℚ) * (Nat.choose (a - 1 + N - r) (N - r) : ℕ)
            = ((N + 1 : ℕ) : ℚ)⁻¹ * ((r : ℚ) * (Nat.choose (a + N - r) (N + 1 - r) : ℕ) +
              ((N + 1 - r : ℕ) : ℚ) * (Nat.choose (a + N - r) (N + 1 - r) : ℕ)) := by
                rw [mul_assoc _ ((a + N - r : ℕ) : ℚ), hidq]; ring
          _ = ((N + 1 : ℕ) : ℚ)⁻¹ * (((r : ℚ) + ((N + 1 - r : ℕ) : ℚ)) * (Nat.choose (a + N - r) (N + 1 - r) : ℕ)) := by ring
          _ = (Nat.choose (a + N - r) (N + 1 - r) : ℕ) := by rw [hsumr]; field_simp [hN1]

lemma fallPoly_zero_denInt {r D : ℕ} (hr : r ≤ D) :
    DenInt (Nat.lcmUpto D) 0 ((fallPoly 0 r : Polynomial ℚ) : PowerSeries ℚ) := by
  induction r with
  | zero => simpa [fallPoly] using DenInt.one (Nat.lcmUpto D)
  | succ k =>
    have hfac : ((fallPoly 0 (k + 1) : Polynomial ℚ) : PowerSeries ℚ) =
        (PowerSeries.C (((k + 1 : ℕ) : ℚ)⁻¹) * PowerSeries.X) *
        ∏ j ∈ Icc 1 k, (1 + PowerSeries.C ((j : ℚ)⁻¹) * PowerSeries.X) := by
      have hpoly : fallPoly 0 (k + 1) = (Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * Polynomial.X) *
          ∏ j ∈ Icc 1 k, (1 + Polynomial.C ((j : ℚ)⁻¹) * Polynomial.X) := by
        unfold fallPoly
        rw [prod_range_succ', Nat.factorial_succ, Nat.cast_mul, mul_inv]
        have hprod : ∏ x ∈ range k, (Polynomial.X + Polynomial.C ((0 + (x + 1) : ℕ) : ℚ)) =
            Polynomial.C (k.factorial : ℚ) * ∏ j ∈ Icc 1 k, (1 + Polynomial.C ((j : ℚ)⁻¹) * Polynomial.X) := by
          have h1 : ∏ x ∈ range k, (Polynomial.X + Polynomial.C ((0 + (x + 1) : ℕ) : ℚ)) =
              ∏ j ∈ Icc 1 k, (Polynomial.X + Polynomial.C (j : ℚ)) := by
            refine prod_nbij (· + 1) (fun x hx ↦ mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (mem_range.mp hx)⟩)
              (fun _ _ _ _ h ↦ by dsimp at h; omega)
              (fun j hj ↦ ⟨j - 1, mem_range.mpr (by have := mem_Icc.mp hj; omega), by dsimp; have := mem_Icc.mp hj; omega⟩)
              (fun x _ ↦ by simp)
          have h2 : (k.factorial : ℚ) = ∏ j ∈ Icc 1 k, (j : ℚ) := by
            rw [← Nat.cast_prod]; congr 1
            generalize k = M
            induction M with
            | zero => simp
            | succ m ih => rw [prod_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.factorial_succ, mul_comm, ih]
          rw [h1, h2, map_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := mem_Icc.mp hj; omega)
          rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hj0, map_one, one_mul, add_comm]
        rw [hprod]
        have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        simp only [Nat.cast_zero, map_zero, add_zero]
        calc Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹ * (k.factorial : ℚ)⁻¹) *
              ((Polynomial.C (k.factorial : ℚ) * ∏ j ∈ Icc 1 k, (1 + Polynomial.C ((j : ℚ)⁻¹) * Polynomial.X)) * Polynomial.X)
            = (Polynomial.C ((k.factorial : ℚ)⁻¹) * Polynomial.C (k.factorial : ℚ)) *
              ((Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * Polynomial.X) *
                ∏ j ∈ Icc 1 k, (1 + Polynomial.C ((j : ℚ)⁻¹) * Polynomial.X)) := by simp only [map_mul]; ring
          _ = (Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * Polynomial.X) *
              ∏ j ∈ Icc 1 k, (1 + Polynomial.C ((j : ℚ)⁻¹) * Polynomial.X) := by
                rw [← map_mul, inv_mul_cancel₀ hkf, map_one, one_mul]
      rw [hpoly, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, coe_poly_prod]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    rw [hfac]
    have h0 : DenInt (Nat.lcmUpto D) 0 (PowerSeries.C (((k + 1 : ℕ) : ℚ)⁻¹) * PowerSeries.X) :=
      DenInt.inv_nat_mul_X (Nat.succ_pos k) (dvd_lcmUpto_of_le (Nat.succ_pos k) hr)
    have hprod : DenInt (Nat.lcmUpto D) (∑ _j ∈ Icc 1 k, 0) (∏ j ∈ Icc 1 k, (1 + PowerSeries.C ((j : ℚ)⁻¹) * PowerSeries.X)) :=
      DenInt.prod fun j hj ↦ (DenInt.one _).add (DenInt.inv_nat_mul_X (mem_Icc.mp hj).1 (dvd_lcmUpto_of_le (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)))
    simpa using h0.mul hprod

lemma fallPoly_denInt {a N D : ℕ} (ha : 1 ≤ a) (hN : N ≤ D) :
    DenInt (Nat.lcmUpto D) 0 ((fallPoly a N : Polynomial ℚ) : PowerSeries ℚ) := by
  rw [fallPoly_chu a N ha, coe_poly_sum]
  refine DenInt.sum fun r hr ↦ ?_
  rw [Polynomial.coe_mul, Polynomial.coe_C]
  simpa using (DenInt.C_int (Nat.lcmUpto D) (Nat.choose (a - 1 + N - r) (N - r) : ℕ)).mul
    (fallPoly_zero_denInt (by have := mem_range.mp hr; omega))

lemma lagrange_block (a N : ℕ) :
    Polynomial.C (N.factorial : ℚ) =
      ∑ k ∈ range (N + 1), Polynomial.C ((-1 : ℚ) ^ k * (Nat.choose N k : ℚ)) *
        ∏ j ∈ (range (N + 1)).erase k, (Polynomial.X + Polynomial.C ((a + j : ℕ) : ℚ)) := by
  let L : Polynomial ℚ := Polynomial.C (N.factorial : ℚ)
  let R : Polynomial ℚ := ∑ k ∈ range (N + 1), Polynomial.C ((-1 : ℚ) ^ k * (Nat.choose N k : ℚ)) *
    ∏ j ∈ (range (N + 1)).erase k, (Polynomial.X + Polynomial.C ((a + j : ℕ) : ℚ))
  change L = R
  have hdegR : R.degree ≤ (N : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    refine (Polynomial.degree_mul_le _ _).trans ?_
    have h1 : (Polynomial.C ((-1 : ℚ) ^ k * (Nat.choose N k : ℚ))).degree ≤ 0 := Polynomial.degree_C_le
    have h2 : (∏ j ∈ (range (N + 1)).erase k, (Polynomial.X + Polynomial.C ((a + j : ℕ) : ℚ))).degree ≤ (N : WithBot ℕ) :=
      (Polynomial.degree_prod_le _ _).trans (by simp only [Polynomial.degree_X_add_C, sum_const, card_erase_of_mem hk, card_range, Nat.add_sub_cancel, nsmul_eq_mul, mul_one, le_rfl])
    exact (add_le_add h1 h2).trans (by simp)
  have hdegDiff : (L - R).degree < ((N + 1 : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sub_le L R) (max_lt ?_ (lt_of_le_of_lt hdegR (by exact_mod_cast Nat.lt_succ_self N)))
    exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.succ_pos N)
  by_contra hne
  have hsub_ne : L - R ≠ 0 := sub_ne_zero.mpr hne
  let pts : Finset ℚ := (range (N + 1)).image fun i ↦ -((a + i : ℕ) : ℚ)
  have hpts_card : pts.card = N + 1 := by
    rw [card_image_of_injective _ (fun i j h ↦ by
      have : ((a + i : ℕ) : ℚ) = ((a + j : ℕ) : ℚ) := neg_inj.mp h
      have : a + i = a + j := Nat.cast_injective this
      omega), card_range]
  have hroots : ∀ x ∈ pts, (L - R).IsRoot x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
    have hL : L.eval (-((a + i : ℕ) : ℚ)) = (N.factorial : ℚ) := by simp [L]
    have hR : R.eval (-((a + i : ℕ) : ℚ)) = (N.factorial : ℚ) := by
      simp only [R, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
      rw [Finset.sum_eq_single i]
      · have hprod_val : ∏ j ∈ (range (N + 1)).erase i, (-((a + i : ℕ) : ℚ) + ((a + j : ℕ) : ℚ)) =
            (-1 : ℚ) ^ i * (i.factorial : ℚ) * ((N - i).factorial : ℚ) := by
          have hiN : i ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hi)
          have hdisj : Disjoint (range i) (Ico (i + 1) (N + 1)) := by
            rw [Finset.disjoint_left]; intro j hj1 hj2; rw [mem_range] at hj1; rw [mem_Ico] at hj2; omega
          have hunion : (range (N + 1)).erase i = range i ∪ Ico (i + 1) (N + 1) := by
            ext j; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
          rw [hunion, prod_union hdisj]
          have hleft : ∏ j ∈ range i, (-((a + i : ℕ) : ℚ) + ((a + j : ℕ) : ℚ)) = (-1 : ℚ) ^ i * (i.factorial : ℚ) := by
            have : ∀ j ∈ range i, -((a + i : ℕ) : ℚ) + ((a + j : ℕ) : ℚ) = (-1 : ℚ) * ((i - j : ℕ) : ℚ) := fun j hj ↦ by
              have := mem_range.mp hj
              have hcast : ((a + i : ℕ) : ℚ) = ((a + j : ℕ) : ℚ) + ((i - j : ℕ) : ℚ) := by exact_mod_cast (by omega : a + i = a + j + (i - j))
              linarith
            rw [prod_congr rfl this, prod_mul_distrib, prod_const, card_range]
            congr 1; rw [← Nat.cast_prod]; congr 1
            have hbij : ∏ j ∈ range i, (i - j) = ∏ k ∈ Icc 1 i, k :=
              prod_nbij (fun j ↦ i - j) (fun j hj ↦ mem_Icc.mpr ⟨by have := mem_range.mp hj; omega, Nat.sub_le i j⟩)
                (fun j₁ hj₁ j₂ hj₂ h ↦ by dsimp at h; have := mem_range.mp hj₁; have := mem_range.mp hj₂; omega)
                (fun k hk ↦ ⟨i - k, mem_range.mpr (by have := mem_Icc.mp hk; omega), by dsimp; have := mem_Icc.mp hk; omega⟩)
                (fun _ _ ↦ rfl)
            rw [hbij]
            generalize i = M
            induction M with
            | zero => simp
            | succ m ih => rw [prod_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.factorial_succ, mul_comm, ih]
          have hright : ∏ j ∈ Ico (i + 1) (N + 1), (-((a + i : ℕ) : ℚ) + ((a + j : ℕ) : ℚ)) = ((N - i).factorial : ℚ) := by
            have : ∀ j ∈ Ico (i + 1) (N + 1), -((a + i : ℕ) : ℚ) + ((a + j : ℕ) : ℚ) = ((j - i : ℕ) : ℚ) := fun j hj ↦ by
              have := mem_Ico.mp hj
              have hcast : ((a + j : ℕ) : ℚ) = ((a + i : ℕ) : ℚ) + ((j - i : ℕ) : ℚ) := by exact_mod_cast (by omega : a + j = a + i + (j - i))
              linarith
            rw [prod_congr rfl this, ← Nat.cast_prod]; congr 1
            have hbij : ∏ j ∈ Ico (i + 1) (N + 1), (j - i) = ∏ k ∈ Icc 1 (N - i), k :=
              prod_nbij (fun j ↦ j - i) (fun j hj ↦ mem_Icc.mpr ⟨by have := mem_Ico.mp hj; omega, by have := mem_Ico.mp hj; omega⟩)
                (fun j₁ hj₁ j₂ hj₂ h ↦ by dsimp at h; have := mem_Ico.mp hj₁; have := mem_Ico.mp hj₂; omega)
                (fun k hk ↦ ⟨i + k, mem_Ico.mpr ⟨by have := mem_Icc.mp hk; omega, by have := mem_Icc.mp hk; omega⟩, by dsimp; omega⟩)
                (fun _ _ ↦ rfl)
            rw [hbij]
            generalize N - i = M
            induction M with
            | zero => simp
            | succ m ih => rw [prod_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.factorial_succ, mul_comm, ih]
          rw [hleft, hright]
        rw [hprod_val]
        have hiN : i ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hch : (Nat.choose N i : ℚ) * (i.factorial : ℚ) * ((N - i).factorial : ℚ) = (N.factorial : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hiN
        have hsign : (-1 : ℚ) ^ i * (-1 : ℚ) ^ i = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℚ) ^ i * (Nat.choose N i : ℚ) * ((-1 : ℚ) ^ i * (i.factorial : ℚ) * ((N - i).factorial : ℚ))
            = ((-1 : ℚ) ^ i * (-1 : ℚ) ^ i) * ((Nat.choose N i : ℚ) * (i.factorial : ℚ) * ((N - i).factorial : ℚ)) := by ring
          _ = (N.factorial : ℚ) := by rw [hsign, hch, one_mul]
      · intro k hk hki
        have hi_mem : i ∈ (range (N + 1)).erase k := mem_erase.mpr ⟨hki.symm, hi⟩
        rw [Finset.prod_eq_zero hi_mem (by ring), mul_zero]
      · intro hni; exact absurd hi hni
    rw [hL, hR]
  have hcard_le : pts.card ≤ (L - R).natDegree := by
    have hsub : pts.val ⊆ (L - R).roots := by
      intro x hx
      rw [Polynomial.mem_roots hsub_ne]
      exact hroots x hx
    calc pts.card = Multiset.card pts.val := rfl
      _ ≤ Multiset.card (L - R).roots := Multiset.card_le_card (Multiset.le_iff_subset pts.nodup |>.mpr hsub)
      _ ≤ (L - R).natDegree := Polynomial.card_roots' (L - R)
  have hdeg_eq : (L - R).degree = ((L - R).natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hsub_ne
  rw [hpts_card] at hcard_le
  rw [hdeg_eq] at hdegDiff
  have hlt : (L - R).natDegree < N + 1 := WithBot.coe_lt_coe.mp hdegDiff
  omega

noncomputable def blockPS (a b m : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (((b - a).factorial : ℚ)) *
    ∏ r ∈ (Icc a b).erase m, invLin (((r : ℤ) - m : ℤ) : ℚ)

lemma blockPS_denInt {a b m D : ℕ} (hab : a ≤ b)
    (hdist : ∀ r ∈ (Icc a b).erase m, ((r : ℤ) - m).natAbs ≤ D) :
    DenInt (Nat.lcmUpto D) (if a ≤ m ∧ m ≤ b then 0 else 1) (blockPS a b m) := by
  set N := b - a
  have hlag := congrArg (fun p : Polynomial ℚ ↦ ((p.comp (Polynomial.X - Polynomial.C (m : ℚ)) : Polynomial ℚ) : PowerSeries ℚ)) (lagrange_block a N)
  have hcomp_lin : ∀ j : ℕ, (((Polynomial.X + Polynomial.C ((a + j : ℕ) : ℚ)).comp (Polynomial.X - Polynomial.C (m : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) =
      PowerSeries.X + PowerSeries.C ((((a + j : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℚ) := fun j ↦ by
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.coe_add, Polynomial.coe_sub,
      Polynomial.coe_X, Polynomial.coe_C, Polynomial.coe_C, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, map_sub]
    ring
  simp only [Polynomial.C_comp, Polynomial.coe_C, Polynomial.sum_comp, Polynomial.mul_comp,
    Polynomial.prod_comp, coe_poly_sum, Polynomial.coe_mul, coe_poly_prod, hcomp_lin] at hlag
  have hmul := congrArg (· * ∏ r ∈ (Icc a b).erase m, invLin (((r : ℤ) - m : ℤ) : ℚ)) hlag
  have hprod_bij : ∀ (s : Finset ℕ), (∀ j ∈ s, a + j ∈ Icc a b) →
      (∏ j ∈ s, (PowerSeries.X + PowerSeries.C ((((a + j : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℚ))) =
      ∏ r ∈ s.image (a + ·), (PowerSeries.X + PowerSeries.C (((r : ℤ) - (m : ℤ) : ℤ) : ℚ)) := fun s _ ↦
    (Finset.prod_image (f := fun r : ℕ ↦ PowerSeries.X + PowerSeries.C (((r : ℤ) - (m : ℤ) : ℤ) : ℚ)) (g := fun j : ℕ ↦ a + j) fun _ _ _ _ h ↦ Nat.add_left_cancel h).symm
  have himg_range : (range (N + 1)).image (a + ·) = Icc a b := by
    ext r; simp only [mem_image, mem_range, mem_Icc]
    exact ⟨fun ⟨j, hj, hr⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨r - a, by omega, by omega⟩⟩
  have hinv_cancel : ∀ r ∈ (Icc a b).erase m,
      (PowerSeries.X + PowerSeries.C (((r : ℤ) - m : ℤ) : ℚ)) * invLin (((r : ℤ) - m : ℤ) : ℚ) = 1 := fun r hr ↦
    mul_invLin (Int.cast_ne_zero.mpr (by have := (mem_erase.mp hr).1; omega))
  change blockPS a b m = _ at hmul
  rw [Finset.sum_mul] at hmul
  split_ifs with hm
  · rw [hmul]
    refine DenInt.sum fun k hk ↦ ?_
    have hk_eq : ((range (N + 1)).erase k).image (a + ·) = (Icc a b).erase (a + k) := by
      ext r; simp only [mem_image, mem_erase, mem_range, mem_Icc]
      exact ⟨fun ⟨j, ⟨hjk, hj⟩, hr⟩ ↦ ⟨by omega, by omega, by omega⟩,
        fun ⟨hrk, h1, h2⟩ ↦ ⟨r - a, ⟨by omega, by omega⟩, by omega⟩⟩
    rw [mul_assoc, hprod_bij _ (fun j hj ↦ mem_Icc.mpr ⟨by omega, by have := mem_range.mp (mem_erase.mp hj).2; omega⟩), hk_eq]
    by_cases hkm : a + k = m
    · rw [hkm, ← Finset.prod_mul_distrib, Finset.prod_eq_one hinv_cancel, mul_one]
      have hcoef : (-1 : ℚ) ^ k * (Nat.choose N k : ℚ) = (((-1 : ℤ) ^ k * (Nat.choose N k : ℤ) : ℤ) : ℚ) := by push_cast; ring
      rw [hcoef]; exact DenInt.C_int _ _
    · have hm_mem : m ∈ (Icc a b).erase (a + k) := mem_erase.mpr ⟨Ne.symm hkm, mem_Icc.mpr hm⟩
      have hak_mem : a + k ∈ (Icc a b).erase m := mem_erase.mpr ⟨hkm, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩⟩
      rw [← Finset.mul_prod_erase _ _ hm_mem, ← Finset.mul_prod_erase _ _ hak_mem]
      have herase_eq : ((Icc a b).erase (a + k)).erase m = ((Icc a b).erase m).erase (a + k) := erase_right_comm
      rw [herase_eq]
      have hmid : (∏ r ∈ ((Icc a b).erase m).erase (a + k), (PowerSeries.X + PowerSeries.C (((r : ℤ) - m : ℤ) : ℚ))) *
          (∏ r ∈ ((Icc a b).erase m).erase (a + k), invLin (((r : ℤ) - m : ℤ) : ℚ)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun r hr ↦ hinv_cancel r (mem_of_mem_erase hr)
      have hsimp : ((PowerSeries.X + PowerSeries.C (((m : ℤ) - m : ℤ) : ℚ)) *
          ∏ r ∈ ((Icc a b).erase m).erase (a + k), (PowerSeries.X + PowerSeries.C (((r : ℤ) - m : ℤ) : ℚ))) *
          (invLin ((((a + k : ℕ) : ℤ) - m : ℤ) : ℚ) *
          ∏ r ∈ ((Icc a b).erase m).erase (a + k), invLin (((r : ℤ) - m : ℤ) : ℚ)) =
          PowerSeries.X * invLin ((((a + k : ℕ) : ℤ) - m : ℤ) : ℚ) := by
        simp only [sub_self, Int.cast_zero, map_zero, add_zero]
        calc (PowerSeries.X * ∏ r ∈ ((Icc a b).erase m).erase (a + k), (PowerSeries.X + PowerSeries.C (((r : ℤ) - m : ℤ) : ℚ))) *
              (invLin ((((a + k : ℕ) : ℤ) - m : ℤ) : ℚ) * ∏ r ∈ ((Icc a b).erase m).erase (a + k), invLin (((r : ℤ) - m : ℤ) : ℚ))
            = (PowerSeries.X * invLin ((((a + k : ℕ) : ℤ) - m : ℤ) : ℚ)) *
              ((∏ r ∈ ((Icc a b).erase m).erase (a + k), (PowerSeries.X + PowerSeries.C (((r : ℤ) - m : ℤ) : ℚ))) *
               ∏ r ∈ ((Icc a b).erase m).erase (a + k), invLin (((r : ℤ) - m : ℤ) : ℚ)) := by ring
          _ = PowerSeries.X * invLin ((((a + k : ℕ) : ℤ) - m : ℤ) : ℚ) := by rw [hmid, mul_one]
      rw [hsimp]
      have hcoef : (-1 : ℚ) ^ k * (Nat.choose N k : ℚ) = (((-1 : ℤ) ^ k * (Nat.choose N k : ℤ) : ℤ) : ℚ) := by push_cast; ring
      rw [hcoef]
      have hne : (((a + k : ℕ) : ℤ) - m) ≠ 0 := by omega
      have hres := (DenInt.C_int (Nat.lcmUpto D) ((-1 : ℤ) ^ k * (Nat.choose N k : ℤ))).mul
        (DenInt.X_mul_invLin hne (dvd_lcmUpto_of_le (Int.natAbs_pos.mpr hne) (hdist (a + k) hak_mem)))
      simpa only [zero_add] using hres
  · rw [hmul]
    refine DenInt.sum fun k hk ↦ ?_
    have hk_eq : ((range (N + 1)).erase k).image (a + ·) = (Icc a b).erase (a + k) := by
      ext r; simp only [mem_image, mem_erase, mem_range, mem_Icc]
      exact ⟨fun ⟨j, ⟨hjk, hj⟩, hr⟩ ↦ ⟨by omega, by omega, by omega⟩,
        fun ⟨hrk, h1, h2⟩ ↦ ⟨r - a, ⟨by omega, by omega⟩, by omega⟩⟩
    have hm_not : m ∉ Icc a b := by simpa [mem_Icc] using hm
    have herase_m : (Icc a b).erase m = Icc a b := erase_eq_of_notMem hm_not
    have hak_mem : a + k ∈ Icc a b := mem_Icc.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩
    rw [mul_assoc, hprod_bij _ (fun j hj ↦ mem_Icc.mpr ⟨by omega, by have := mem_range.mp (mem_erase.mp hj).2; omega⟩),
      hk_eq, herase_m, ← Finset.mul_prod_erase _ _ hak_mem]
    have hmid : (∏ r ∈ (Icc a b).erase (a + k), (PowerSeries.X + PowerSeries.C (((r : ℤ) - m : ℤ) : ℚ))) *
        (∏ r ∈ (Icc a b).erase (a + k), invLin (((r : ℤ) - m : ℤ) : ℚ)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun r hr ↦ hinv_cancel r (by rw [herase_m]; exact mem_of_mem_erase hr)
    have hsimp : PowerSeries.C ((-1 : ℚ) ^ k * (Nat.choose N k : ℚ)) *
        ((∏ r ∈ (Icc a b).erase (a + k), (PowerSeries.X + PowerSeries.C (((r : ℤ) - m : ℤ) : ℚ))) *
          (invLin ((((a + k : ℕ) : ℤ) - m : ℤ) : ℚ) * ∏ r ∈ (Icc a b).erase (a + k), invLin (((r : ℤ) - m : ℤ) : ℚ))) =
        PowerSeries.C ((-1 : ℚ) ^ k * (Nat.choose N k : ℚ)) * invLin ((((a + k : ℕ) : ℤ) - m : ℤ) : ℚ) := by
      calc _ = PowerSeries.C ((-1 : ℚ) ^ k * (Nat.choose N k : ℚ)) * invLin ((((a + k : ℕ) : ℤ) - m : ℤ) : ℚ) *
            ((∏ r ∈ (Icc a b).erase (a + k), (PowerSeries.X + PowerSeries.C (((r : ℤ) - m : ℤ) : ℚ))) *
              ∏ r ∈ (Icc a b).erase (a + k), invLin (((r : ℤ) - m : ℤ) : ℚ)) := by ring
        _ = _ := by rw [hmid, mul_one]
    rw [hsimp]
    have hcoef : (-1 : ℚ) ^ k * (Nat.choose N k : ℚ) = (((-1 : ℤ) ^ k * (Nat.choose N k : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [hcoef]
    have hne : (((a + k : ℕ) : ℤ) - m) ≠ 0 := by
      intro h; apply hm_not; rw [show m = a + k by omega]; exact hak_mem
    have hres := (DenInt.C_int (Nat.lcmUpto D) ((-1 : ℤ) ^ k * (Nat.choose N k : ℤ))).mul
      (DenInt.invLin_one hne (dvd_lcmUpto_of_le (Int.natAbs_pos.mpr hne) (hdist (a + k) (by rw [herase_m]; exact hak_mem))))
    simpa only [zero_add] using hres

/- ### Part 2: p-adic valuation bounds for `91 * n < p ^ 2` -/

def ValGe (p : ℕ) (B : ℤ) (f : PowerSeries ℚ) : Prop :=
  ∀ d, PowerSeries.coeff d f = 0 ∨ B - (d : ℤ) ≤ padicValRat p (PowerSeries.coeff d f)

lemma ValGe.mono {p : ℕ} {B₁ B₂ : ℤ} {f : PowerSeries ℚ} (h : B₁ ≤ B₂) (hf : ValGe p B₂ f) : ValGe p B₁ f :=
  fun d ↦ (hf d).imp id fun hd ↦ by omega

lemma ValGe.one (p : ℕ) : ValGe p 0 1 := fun d ↦ by
  rw [PowerSeries.coeff_one]; split_ifs with h
  · subst h; right; simp
  · left; rfl

lemma ValGe.C_rat {p : ℕ} [Fact p.Prime] {c : ℚ} (_hc : c ≠ 0) :
    ValGe p (padicValRat p c) (PowerSeries.C c) := fun d ↦ by
  rw [PowerSeries.coeff_C]; split_ifs with h
  · subst h; right; simp
  · left; rfl

lemma ValGe.C_int {p : ℕ} [Fact p.Prime] (z : ℤ) : ValGe p 0 (PowerSeries.C (z : ℚ)) := fun d ↦ by
  rw [PowerSeries.coeff_C]; split_ifs with h
  · subst h
    rcases eq_or_ne z 0 with rfl | hz
    · left; simp
    · right; rw [padicValRat.of_int]; simp
  · left; rfl

lemma ValGe.add {p : ℕ} [Fact p.Prime] {B : ℤ} {f g : PowerSeries ℚ}
    (hf : ValGe p B f) (hg : ValGe p B g) : ValGe p B (f + g) := fun d ↦ by
  rw [map_add]
  by_cases hfg : PowerSeries.coeff d f + PowerSeries.coeff d g = 0
  · exact Or.inl hfg
  · right
    rcases hf d with h1 | h1
    · rw [h1, zero_add] at hfg ⊢; exact (hg d).resolve_left hfg
    · rcases hg d with h2 | h2
      · rw [h2, add_zero] at hfg ⊢; exact h1
      · exact (le_min h1 h2).trans (padicValRat.min_le_padicValRat_add hfg)

lemma ValGe.sum {ι : Type*} {s : Finset ι} {p : ℕ} [Fact p.Prime] {B : ℤ} {f : ι → PowerSeries ℚ}
    (hf : ∀ i ∈ s, ValGe p B (f i)) : ValGe p B (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ ↦ Or.inl (by simp)
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

lemma ValGe.mul {p : ℕ} [Fact p.Prime] {B₁ B₂ : ℤ} {f g : PowerSeries ℚ}
    (hf : ValGe p B₁ f) (hg : ValGe p B₂ g) : ValGe p (B₁ + B₂) (f * g) := fun d ↦ by
  rw [PowerSeries.coeff_mul]
  have hterm : ∀ q ∈ antidiagonal d,
      PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g = 0 ∨
      B₁ + B₂ - (d : ℤ) ≤ padicValRat p (PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g) := fun q hq ↦ by
    rcases hf q.1 with h1 | h1
    · exact Or.inl (by simp [h1])
    · rcases hg q.2 with h2 | h2
      · exact Or.inl (by simp [h2])
      · by_cases h10 : PowerSeries.coeff q.1 f = 0
        · exact Or.inl (by simp [h10])
        · by_cases h20 : PowerSeries.coeff q.2 g = 0
          · exact Or.inl (by simp [h20])
          · right
            rw [padicValRat.mul h10 h20]
            have hd : q.1 + q.2 = d := mem_antidiagonal.mp hq
            omega
  clear hf hg
  generalize (antidiagonal d) = A at hterm ⊢
  induction A using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert a s ha ih =>
    rw [sum_insert ha]
    by_cases hsum : PowerSeries.coeff a.1 f * PowerSeries.coeff a.2 g + ∑ x ∈ s, PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g = 0
    · exact Or.inl hsum
    · right
      rcases hterm a (mem_insert_self a s) with h1 | h1
      · rw [h1, zero_add] at hsum ⊢
        exact (ih fun q hq ↦ hterm q (mem_insert_of_mem hq)).resolve_left hsum
      · rcases ih (fun q hq ↦ hterm q (mem_insert_of_mem hq)) with h2 | h2
        · rw [h2, add_zero] at hsum ⊢; exact h1
        · exact (le_min h1 h2).trans (padicValRat.min_le_padicValRat_add hsum)

lemma ValGe.pow {p : ℕ} [Fact p.Prime] {B : ℤ} {f : PowerSeries ℚ} (hf : ValGe p B f) (m : ℕ) :
    ValGe p (m * B) (f ^ m) := by
  induction m with
  | zero => simpa using ValGe.one p
  | succ m ih =>
    rw [pow_succ, show ((m + 1 : ℕ) : ℤ) * B = m * B + B by push_cast; ring]
    exact ih.mul hf

lemma ValGe.prod {ι : Type*} {s : Finset ι} {p : ℕ} [Fact p.Prime] {B : ι → ℤ} {f : ι → PowerSeries ℚ}
    (hf : ∀ i ∈ s, ValGe p (B i) (f i)) : ValGe p (∑ i ∈ s, B i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ValGe.one p
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

lemma ValGe.negPS {p : ℕ} [Fact p.Prime] {B : ℤ} {f : PowerSeries ℚ} (hf : ValGe p B f) :
    ValGe p B (negPS f) := fun d ↦ by
  rw [coeff_negPS]
  rcases hf d with h | h
  · exact Or.inl (by simp [h])
  · by_cases h0 : PowerSeries.coeff d f = 0
    · exact Or.inl (by simp [h0])
    · right
      rw [padicValRat.mul (pow_ne_zero d (by norm_num)) h0, padicValRat.pow (-1 : ℚ),
        padicValRat.neg, padicValRat.one]
      simpa using h

lemma padicValNat_factorial_of_lt_sq {p M : ℕ} [hp : Fact p.Prime] (hM : M < p ^ 2) :
    padicValNat p M.factorial = M / p := by
  have hlog : Nat.log p M < 2 := by
    by_cases h0 : M = 0
    · subst h0; simp
    · exact (Nat.log_lt_iff_lt_pow hp.out.one_lt h0).mpr hM
  rw [padicValNat_factorial hlog]
  rw [show Finset.Ico 1 2 = {1} by decide]; simp

lemma padicValNat_of_lt_sq {p k : ℕ} [hp : Fact p.Prime] (hk0 : 0 < k) (hlt : k < p ^ 2) :
    padicValNat p k = if p ∣ k then 1 else 0 := by
  split_ifs with hdvd
  · have hge : 1 ≤ padicValNat p k := one_le_padicValNat_of_dvd hk0.ne' hdvd
    have hlt2 : padicValNat p k < 2 := by
      by_contra h2
      have h2' : p ^ 2 ∣ k := (padicValNat_dvd_iff_le hk0.ne').mpr (by omega)
      have := Nat.le_of_dvd hk0 h2'
      omega
    omega
  · exact padicValNat.eq_zero_of_not_dvd hdvd

lemma ValGe.X_add_nat {p k : ℕ} [hp : Fact p.Prime] (hk0 : 0 < k) (hlt : k < p ^ 2) :
    ValGe p (if p ∣ k then 1 else 0) (PowerSeries.X + PowerSeries.C (k : ℚ)) := fun d ↦ by
  rw [map_add, PowerSeries.coeff_X, PowerSeries.coeff_C]
  match d with
  | 0 =>
    right; simp only [zero_ne_one, ↓reduceIte, zero_add, Nat.cast_zero, sub_zero,
      padicValRat.of_nat, padicValNat_of_lt_sq hk0 hlt]
    split_ifs <;> simp
  | 1 =>
    right; simp only [↓reduceIte, one_ne_zero, add_zero, padicValRat.one, Nat.cast_one]
    split_ifs <;> omega
  | d + 2 => left; simp

lemma ValGe.invLin_int {p : ℕ} [hp : Fact p.Prime] {k : ℤ} (hk : k ≠ 0) (hlt : k.natAbs < p ^ 2) :
    ValGe p (-(if (p : ℤ) ∣ k then 1 else 0)) (invLin (k : ℚ)) := fun d ↦ by
  right
  rw [coeff_invLin]
  have hkq : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [padicValRat.div (pow_ne_zero d (by norm_num)) (pow_ne_zero _ hkq), padicValRat.pow (-1 : ℚ),
    padicValRat.neg, padicValRat.one, padicValRat.pow (k : ℚ), padicValRat.of_int]
  have hnat : padicValInt p k = padicValNat p k.natAbs := rfl
  rw [hnat, padicValNat_of_lt_sq (Int.natAbs_pos.mpr hk) hlt]
  have hdvd_iff : p ∣ k.natAbs ↔ (p : ℤ) ∣ k := Int.natCast_dvd.symm
  simp only [hdvd_iff]
  split_ifs <;> push_cast <;> omega

lemma floor_div_nat_eq {p m : ℕ} (hp : 0 < p) : ⌊(m : ℝ) / p⌋ = ((m / p : ℕ) : ℤ) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hpR]
    exact_mod_cast Nat.div_mul_le_self m p
  · rw [div_lt_iff₀ hpR]
    have := Nat.lt_div_mul_add hp (a := m)
    have : m < (m / p + 1) * p := by nlinarith
    exact_mod_cast this

lemma floor_neg_div_nat_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ⌊(-(q : ℝ)) / p⌋ = -1 - (((q - 1) / p : ℕ) : ℤ) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [Int.floor_eq_iff]
  have hq1 : (q - 1) / p * p ≤ q - 1 := Nat.div_mul_le_self (q - 1) p
  have hq2 : q - 1 < ((q - 1) / p + 1) * p := by nlinarith [Nat.lt_div_mul_add hp (a := q - 1)]
  have hq3 : q ≤ (q - 1) / p * p + p := by rw [add_mul, one_mul] at hq2; omega
  have hq4 : (q - 1) / p * p < q := by omega
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hpR, Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    have : (q : ℝ) ≤ (((q - 1) / p : ℕ) : ℝ) * p + p := by exact_mod_cast hq3
    linarith
  · rw [div_lt_iff₀ hpR, Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    have : (((q - 1) / p : ℕ) : ℝ) * p < q := by exact_mod_cast hq4
    linarith

lemma card_dvd_Icc {p a b : ℕ} (hp : 0 < p) (ha : 1 ≤ a) (_hab : a ≤ b) :
    ((Icc a b).filter (p ∣ ·)).card = b / p - (a - 1) / p := by
  have hbij : ((Icc a b).filter (p ∣ ·)).card = (Ioc ((a - 1) / p) (b / p)).card := by
    refine Finset.card_nbij' (· / p) (p * ·) ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_coe, mem_filter, mem_Icc] at hk
      rw [mem_coe, mem_Ioc]
      obtain ⟨t, rfl⟩ := hk.2
      dsimp only
      rw [Nat.mul_div_cancel_left t hp]
      exact ⟨(Nat.div_lt_iff_lt_mul hp).mpr (by rw [mul_comm]; omega),
        (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact hk.1.2)⟩
    · intro t ht
      rw [mem_coe, mem_Ioc] at ht
      rw [mem_coe, mem_filter, mem_Icc]
      have h1 : (a - 1) / p + 1 ≤ t := ht.1
      have h2 : a - 1 < ((a - 1) / p + 1) * p := by nlinarith [Nat.lt_div_mul_add hp (a := a - 1)]
      have h3 := (Nat.le_div_iff_mul_le hp).mp ht.2
      have h4 : ((a - 1) / p + 1) * p ≤ t * p := Nat.mul_le_mul_right p h1
      dsimp only
      exact ⟨⟨by rw [mul_comm]; omega, by rw [mul_comm]; exact h3⟩, dvd_mul_right p t⟩
    · intro k hk
      rw [mem_coe, mem_filter] at hk
      exact Nat.mul_div_cancel' hk.2
    · intro t _
      exact Nat.mul_div_cancel_left t hp
  rw [hbij, Nat.card_Ioc]

lemma card_dvd_Icc_erase {p a b m : ℕ} (hp : 0 < p) (hab : a ≤ b) :
    ((((Icc a b).erase m).filter fun r : ℕ ↦ (p : ℤ) ∣ ((r : ℤ) - (m : ℤ))).card : ℤ) =
      ⌊((b : ℝ) - m) / p⌋ + ⌊((m : ℝ) - a) / p⌋ + if a ≤ m ∧ m ≤ b then 0 else 1 := by
  by_cases hm : a ≤ m ∧ m ≤ b
  · rw [if_pos hm, add_zero]
    have hbm : ((b : ℝ) - m) / p = ((b - m : ℕ) : ℝ) / p := by rw [Nat.cast_sub hm.2]
    have hma : ((m : ℝ) - a) / p = ((m - a : ℕ) : ℝ) / p := by rw [Nat.cast_sub hm.1]
    rw [hbm, hma, floor_div_nat_eq hp, floor_div_nat_eq hp]
    have hdisj : Disjoint ((Ico a m).filter fun r : ℕ ↦ (p : ℤ) ∣ ((r : ℤ) - (m : ℤ)))
        ((Ioc m b).filter fun r : ℕ ↦ (p : ℤ) ∣ ((r : ℤ) - (m : ℤ))) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      have := (mem_Ico.mp (mem_filter.mp h1).1).2; have := (mem_Ioc.mp (mem_filter.mp h2).1).1; omega
    have hunion : ((Icc a b).erase m).filter (fun r : ℕ ↦ (p : ℤ) ∣ ((r : ℤ) - (m : ℤ))) =
        ((Ico a m).filter fun r : ℕ ↦ (p : ℤ) ∣ ((r : ℤ) - (m : ℤ))) ∪
        ((Ioc m b).filter fun r : ℕ ↦ (p : ℤ) ∣ ((r : ℤ) - (m : ℤ))) := by
      ext r; simp only [mem_filter, mem_erase, mem_Icc, mem_union, mem_Ico, mem_Ioc]; omega
    rw [hunion, card_union_of_disjoint hdisj, Nat.cast_add]
    have h1 : ((Ico a m).filter fun r : ℕ ↦ (p : ℤ) ∣ ((r : ℤ) - (m : ℤ))).card = (m - a) / p := by
      by_cases hma0 : m = a
      · subst hma0; simp
      · have hbij : ((Ico a m).filter fun r : ℕ ↦ (p : ℤ) ∣ ((r : ℤ) - (m : ℤ))).card =
            ((Icc 1 (m - a)).filter (p ∣ ·)).card := by
          refine Finset.card_nbij' (fun r ↦ m - r) (fun k ↦ m - k) ?_ ?_ ?_ ?_
          · intro r hr
            rw [mem_coe, mem_filter, mem_Ico] at hr
            rw [mem_coe, mem_filter, mem_Icc]; dsimp only
            refine ⟨⟨by omega, by omega⟩, Int.natCast_dvd_natCast.mp ?_⟩
            rw [Nat.cast_sub hr.1.2.le]; simpa using dvd_neg.mpr hr.2
          · intro k hk
            rw [mem_coe, mem_filter, mem_Icc] at hk
            rw [mem_coe, mem_filter, mem_Ico]; dsimp only
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [show ((m - k : ℕ) : ℤ) - (m : ℤ) = -(k : ℤ) by rw [Nat.cast_sub (by omega)]; ring]
            exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hk.2)
          · intro r hr; rw [mem_coe, mem_filter, mem_Ico] at hr; dsimp only; omega
          · intro k hk; rw [mem_coe, mem_filter, mem_Icc] at hk; dsimp only; omega
        rw [hbij, card_dvd_Icc hp (by omega) (by omega)]; simp
    have h2 : ((Ioc m b).filter fun r : ℕ ↦ (p : ℤ) ∣ ((r : ℤ) - (m : ℤ))).card = (b - m) / p := by
      by_cases hbm0 : b = m
      · subst hbm0; simp
      · have hbij : ((Ioc m b).filter fun r : ℕ ↦ (p : ℤ) ∣ ((r : ℤ) - (m : ℤ))).card =
            ((Icc 1 (b - m)).filter (p ∣ ·)).card := by
          refine Finset.card_nbij' (fun r ↦ r - m) (fun k ↦ m + k) ?_ ?_ ?_ ?_
          · intro r hr
            rw [mem_coe, mem_filter, mem_Ioc] at hr
            rw [mem_coe, mem_filter, mem_Icc]; dsimp only
            refine ⟨⟨by omega, by omega⟩, Int.natCast_dvd_natCast.mp ?_⟩
            rw [Nat.cast_sub hr.1.1.le]; exact hr.2
          · intro k hk
            rw [mem_coe, mem_filter, mem_Icc] at hk
            rw [mem_coe, mem_filter, mem_Ioc]; dsimp only
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [show ((m + k : ℕ) : ℤ) - (m : ℤ) = (k : ℤ) by push_cast; ring]
            exact Int.natCast_dvd_natCast.mpr hk.2
          · intro r hr; rw [mem_coe, mem_filter, mem_Ioc] at hr; dsimp only; omega
          · intro k _; dsimp only; omega
        rw [hbij, card_dvd_Icc hp (by omega) (by omega)]; simp
    rw [h1, h2]; ring
  · rw [if_neg hm]
    have hm_not : m ∉ Icc a b := by simpa [mem_Icc] using hm
    rw [erase_eq_of_notMem hm_not]
    rcases lt_or_gt_of_ne (show m ≠ a by intro h; subst h; exact hm ⟨le_rfl, hab⟩) with hma | ham
    · have hmb : m < b := lt_of_lt_of_le hma hab
      have hbij : ((Icc a b).filter fun r : ℕ ↦ (p : ℤ) ∣ ((r : ℤ) - (m : ℤ))).card =
          ((Icc (a - m) (b - m)).filter (p ∣ ·)).card := by
        refine Finset.card_nbij' (fun r ↦ r - m) (fun k ↦ m + k) ?_ ?_ ?_ ?_
        · intro r hr
          rw [mem_coe, mem_filter, mem_Icc] at hr
          rw [mem_coe, mem_filter, mem_Icc]; dsimp only
          exact ⟨⟨by omega, by omega⟩, Int.natCast_dvd_natCast.mp (by rw [Nat.cast_sub (by omega)]; exact hr.2)⟩
        · intro k hk
          rw [mem_coe, mem_filter, mem_Icc] at hk
          rw [mem_coe, mem_filter, mem_Icc]; dsimp only
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [show ((m + k : ℕ) : ℤ) - (m : ℤ) = (k : ℤ) by push_cast; ring]
          exact Int.natCast_dvd_natCast.mpr hk.2
        · intro r hr; rw [mem_coe, mem_filter, mem_Icc] at hr; dsimp only; omega
        · intro k _; dsimp only; omega
      rw [hbij, card_dvd_Icc hp (by omega) (by omega)]
      have hbm : ((b : ℝ) - m) / p = ((b - m : ℕ) : ℝ) / p := by rw [Nat.cast_sub hmb.le]
      have hma' : ((m : ℝ) - a) / p = (-((a - m : ℕ) : ℝ)) / p := by rw [Nat.cast_sub hma.le]; ring
      rw [hbm, hma', floor_div_nat_eq hp, floor_neg_div_nat_eq hp (by omega)]
      have hle : (a - m - 1) / p ≤ (b - m) / p := Nat.div_le_div_right (by omega)
      rw [Nat.cast_sub hle]; ring
    · have hbm : b < m := by omega
      have hbij : ((Icc a b).filter fun r : ℕ ↦ (p : ℤ) ∣ ((r : ℤ) - (m : ℤ))).card =
          ((Icc (m - b) (m - a)).filter (p ∣ ·)).card := by
        refine Finset.card_nbij' (fun r ↦ m - r) (fun k ↦ m - k) ?_ ?_ ?_ ?_
        · intro r hr
          rw [mem_coe, mem_filter, mem_Icc] at hr
          rw [mem_coe, mem_filter, mem_Icc]; dsimp only
          exact ⟨⟨by omega, by omega⟩, Int.natCast_dvd_natCast.mp (by rw [Nat.cast_sub (by omega)]; simpa using dvd_neg.mpr hr.2)⟩
        · intro k hk
          rw [mem_coe, mem_filter, mem_Icc] at hk
          rw [mem_coe, mem_filter, mem_Icc]; dsimp only
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [show ((m - k : ℕ) : ℤ) - (m : ℤ) = -(k : ℤ) by rw [Nat.cast_sub (by omega)]; ring]
          exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hk.2)
        · intro r hr; rw [mem_coe, mem_filter, mem_Icc] at hr; dsimp only; omega
        · intro k hk; rw [mem_coe, mem_filter, mem_Icc] at hk; dsimp only; omega
      rw [hbij, card_dvd_Icc hp (by omega) (by omega)]
      have hbm' : ((b : ℝ) - m) / p = (-((m - b : ℕ) : ℝ)) / p := by rw [Nat.cast_sub hbm.le]; ring
      have hma' : ((m : ℝ) - a) / p = ((m - a : ℕ) : ℝ) / p := by rw [Nat.cast_sub ham.le]
      rw [hbm', hma', floor_neg_div_nat_eq hp (by omega), floor_div_nat_eq hp]
      have hle : (m - b - 1) / p ≤ (m - a) / p := Nat.div_le_div_right (by omega)
      rw [Nat.cast_sub hle]; ring

/- ### Part 3: Zudilin's rational function `R_n`, decomposition, antisymmetry, linear form `F_n` -/

def C_n (n : ℕ) : ℚ :=
  (∏ u ∈ Icc 1 10, (((35 - 2 * u) * n).factorial : ℚ)) / (((27 * n).factorial : ℚ) ^ 6)

def mu (n m : ℕ) : ℕ :=
  ((Icc (1 : ℕ) 10).filter fun u ↦ (1 + u) * n ≤ m ∧ m ≤ (36 - u) * n).card

lemma mu_le_ten (n m : ℕ) : mu n m ≤ 10 :=
  (card_filter_le _ _).trans (by decide)

lemma mu_pos_iff {n m : ℕ} (_hn : 1 ≤ n) : 1 ≤ mu n m ↔ 2 * n ≤ m ∧ m ≤ 35 * n := by
  unfold mu
  rw [Nat.one_le_iff_ne_zero, card_ne_zero, Finset.nonempty_iff_ne_empty]
  constructor
  · intro hne
    obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    rw [mem_filter, mem_Icc] at hu
    exact ⟨le_trans (Nat.mul_le_mul_right n (by omega)) hu.2.1, le_trans hu.2.2 (Nat.mul_le_mul_right n (by omega))⟩
  · intro ⟨h1, h2⟩
    refine Finset.nonempty_iff_ne_empty.mp ⟨1, mem_filter.mpr ⟨by decide, by omega, by omega⟩⟩

lemma mu_symm (n m : ℕ) (hhi : m ≤ 35 * n) : mu n (37 * n - m) = mu n m := by
  unfold mu
  congr 1; ext u
  simp only [mem_filter, mem_Icc]
  refine and_congr_right fun hu ↦ ?_
  have h1 : (1 + u) * n + (36 - u) * n = 37 * n := by rw [← add_mul]; congr 1; omega
  omega

lemma mu_le_of_gt {n m : ℕ} : (34 * n < m → mu n m ≤ 1) ∧ (33 * n < m → mu n m ≤ 2) := by
  constructor
  · intro hm
    have hsub : ((Icc (1 : ℕ) 10).filter fun u ↦ (1 + u) * n ≤ m ∧ m ≤ (36 - u) * n) ⊆ {1} := by
      intro u hu; rw [mem_filter, mem_Icc] at hu; rw [mem_singleton]
      by_contra hu1
      have : (36 - u) * n ≤ 34 * n := Nat.mul_le_mul_right n (by omega)
      omega
    exact (card_le_card hsub).trans (by simp)
  · intro hm
    have hsub : ((Icc (1 : ℕ) 10).filter fun u ↦ (1 + u) * n ≤ m ∧ m ≤ (36 - u) * n) ⊆ {1, 2} := by
      intro u hu; rw [mem_filter, mem_Icc] at hu; simp only [mem_insert, mem_singleton]
      by_contra hu12; push Not at hu12
      have : (36 - u) * n ≤ 33 * n := Nat.mul_le_mul_right n (by omega)
      omega
    exact (card_le_card hsub).trans (by decide)

noncomputable def P_n (n : ℕ) : Polynomial ℚ :=
  Polynomial.C (C_n n) * (Polynomial.C ((37 * n : ℕ) : ℚ) + Polynomial.C 2 * Polynomial.X) *
    (∏ m ∈ Icc 1 (27 * n), (Polynomial.X - Polynomial.C (m : ℚ))) ^ 3 *
    (∏ m ∈ Icc (37 * n + 1) (64 * n), (Polynomial.X + Polynomial.C (m : ℚ))) ^ 3

noncomputable def Q_n (n : ℕ) : Polynomial ℚ :=
  ∏ u ∈ Icc (1 : ℕ) 10, ∏ r ∈ Icc ((1 + u) * n) ((36 - u) * n), (Polynomial.X + Polynomial.C (r : ℚ))

noncomputable def Q_wo (n m : ℕ) : Polynomial ℚ :=
  ∏ u ∈ Icc (1 : ℕ) 10, ∏ r ∈ (Icc ((1 + u) * n) ((36 - u) * n)).erase m, (Polynomial.X + Polynomial.C (r : ℚ))

lemma Q_n_eq_pow_mul_Q_wo (n m : ℕ) : Q_n n = (Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m) * Q_wo n m := by
  unfold Q_n Q_wo mu
  have hterm : ∀ u ∈ Icc (1 : ℕ) 10,
      ∏ r ∈ Icc ((1 + u) * n) ((36 - u) * n), (Polynomial.X + Polynomial.C (r : ℚ)) =
      (if (1 + u) * n ≤ m ∧ m ≤ (36 - u) * n then Polynomial.X + Polynomial.C (m : ℚ) else 1) *
        ∏ r ∈ (Icc ((1 + u) * n) ((36 - u) * n)).erase m, (Polynomial.X + Polynomial.C (r : ℚ)) := fun u _ ↦ by
    split_ifs with hm
    · exact (Finset.mul_prod_erase _ _ (mem_Icc.mpr hm)).symm
    · rw [one_mul, erase_eq_of_notMem (by simpa [mem_Icc] using hm)]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

lemma Q_n_eq_prod_pow {n : ℕ} (_hn : 1 ≤ n) :
    Q_n n = ∏ m ∈ Icc (2 * n) (35 * n), (Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m) := by
  unfold Q_n mu
  have hsub : ∀ u ∈ Icc (1 : ℕ) 10, Icc ((1 + u) * n) ((36 - u) * n) ⊆ Icc (2 * n) (35 * n) := fun u hu ↦
    Icc_subset_Icc (Nat.mul_le_mul_right n (by have := (mem_Icc.mp hu).1; omega))
      (Nat.mul_le_mul_right n (by have := (mem_Icc.mp hu).1; omega))
  have h1 : ∀ u ∈ Icc (1 : ℕ) 10,
      ∏ r ∈ Icc ((1 + u) * n) ((36 - u) * n), (Polynomial.X + Polynomial.C (r : ℚ)) =
      ∏ m ∈ Icc (2 * n) (35 * n), if (1 + u) * n ≤ m ∧ m ≤ (36 - u) * n then Polynomial.X + Polynomial.C (m : ℚ) else 1 := fun u hu ↦ by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext m; simp only [mem_filter, mem_Icc]; constructor
    · intro h; exact ⟨hsub u hu (mem_Icc.mpr h) |> mem_Icc.mp, h⟩
    · intro h; exact h.2
  rw [Finset.prod_congr rfl h1, Finset.prod_comm]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

lemma Q_n_monic (n : ℕ) : (Q_n n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _

lemma Q_wo_monic (n m : ℕ) : (Q_wo n m).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _

lemma natDegree_Q_n (n : ℕ) : (Q_n n).natDegree = 240 * n + 10 := by
  unfold Q_n
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _]
  have hinner : ∀ u ∈ Icc (1 : ℕ) 10,
      (∏ r ∈ Icc ((1 + u) * n) ((36 - u) * n), (Polynomial.X + Polynomial.C (r : ℚ))).natDegree = (35 - 2 * u) * n + 1 := fun u hu ↦ by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _]
    simp only [Polynomial.natDegree_X_add_C, sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
    have h1 : (1 + u) * n ≤ (36 - u) * n := Nat.mul_le_mul_right n (by have := mem_Icc.mp hu; omega)
    have h2 : (36 - u) * n - (1 + u) * n = (35 - 2 * u) * n := by rw [← Nat.sub_mul]; congr 1; have := mem_Icc.mp hu; omega
    omega
  rw [Finset.sum_congr rfl hinner, show Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
  simp; omega

lemma natDegree_Q_wo (n m : ℕ) : (Q_wo n m).natDegree + mu n m = 240 * n + 10 := by
  have h := congrArg Polynomial.natDegree (Q_n_eq_pow_mul_Q_wo n m)
  rw [natDegree_Q_n, ((Polynomial.monic_X_add_C _).pow _).natDegree_mul (Q_wo_monic n m),
    Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one] at h
  omega

lemma natDegree_P_n_le (n : ℕ) : (P_n n).natDegree ≤ 162 * n + 1 := by
  unfold P_n
  have h1 : (Polynomial.C (C_n n) * (Polynomial.C ((37 * n : ℕ) : ℚ) + Polynomial.C 2 * Polynomial.X)).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_C]; exact Nat.zero_le 1
    · refine (Polynomial.natDegree_mul_le).trans ?_; simp [Polynomial.natDegree_C, Polynomial.natDegree_X]
  have h2 : ((∏ m ∈ Icc 1 (27 * n), (Polynomial.X - Polynomial.C (m : ℚ))) ^ 3).natDegree ≤ 81 * n := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have : (∏ m ∈ Icc 1 (27 * n), (Polynomial.X - Polynomial.C (m : ℚ))).natDegree ≤ 27 * n := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simp only [Polynomial.natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, Nat.card_Icc]; omega
    omega
  have h3 : ((∏ m ∈ Icc (37 * n + 1) (64 * n), (Polynomial.X + Polynomial.C (m : ℚ))) ^ 3).natDegree ≤ 81 * n := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have : (∏ m ∈ Icc (37 * n + 1) (64 * n), (Polynomial.X + Polynomial.C (m : ℚ))).natDegree ≤ 27 * n := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simp only [Polynomial.natDegree_X_add_C, sum_const, smul_eq_mul, mul_one, Nat.card_Icc]; omega
    omega
  exact (Polynomial.natDegree_mul_le).trans (by have := Polynomial.natDegree_mul_le (p := Polynomial.C (C_n n) * (Polynomial.C ((37 * n : ℕ) : ℚ) + Polynomial.C 2 * Polynomial.X)) (q := (∏ m ∈ Icc 1 (27 * n), (Polynomial.X - Polynomial.C (m : ℚ))) ^ 3); omega)

noncomputable def fPS (n m : ℕ) : PowerSeries ℚ :=
  (PowerSeries.C (((37 * n : ℤ) - 2 * (m : ℤ) : ℤ) : ℚ) + PowerSeries.C 2 * PowerSeries.X) *
    (PowerSeries.C ((-1 : ℚ) ^ (27 * n)) * negPS ((fallPoly (m + 1) (27 * n) : Polynomial ℚ) : PowerSeries ℚ)) ^ 3 *
    ((fallPoly (37 * n - m + 1) (27 * n) : Polynomial ℚ) : PowerSeries ℚ) ^ 3 *
    ∏ u ∈ Icc (1 : ℕ) 10, blockPS ((1 + u) * n) ((36 - u) * n) m

noncomputable def cCoeff (n i m : ℕ) : ℚ :=
  if 1 ≤ i ∧ i ≤ mu n m then PowerSeries.coeff (mu n m - i) (fPS n m) else 0

lemma fPS_mul_Q_wo_comp {n m : ℕ} (hm : m ≤ 35 * n) :
    fPS n m * (((Q_wo n m).comp (Polynomial.X - Polynomial.C (m : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) =
      (((P_n n).comp (Polynomial.X - Polynomial.C (m : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) := by
  have hQ_comp : (((Q_wo n m).comp (Polynomial.X - Polynomial.C (m : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) =
      ∏ u ∈ Icc (1 : ℕ) 10, ∏ r ∈ (Icc ((1 + u) * n) ((36 - u) * n)).erase m,
        (PowerSeries.X + PowerSeries.C (((r : ℤ) - (m : ℤ) : ℤ) : ℚ)) := by
    unfold Q_wo
    simp only [Polynomial.prod_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, coe_poly_prod]
    refine Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, Polynomial.coe_C,
      Int.cast_sub, Int.cast_natCast, Int.cast_natCast, map_sub]
    ring
  have hblock_mul : (∏ u ∈ Icc (1 : ℕ) 10, blockPS ((1 + u) * n) ((36 - u) * n) m) *
      (((Q_wo n m).comp (Polynomial.X - Polynomial.C (m : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) =
      PowerSeries.C (∏ u ∈ Icc (1 : ℕ) 10, (((35 - 2 * u) * n).factorial : ℚ)) := by
    rw [hQ_comp, ← Finset.prod_mul_distrib, map_prod]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    unfold blockPS
    have hsub : (36 - u) * n - (1 + u) * n = (35 - 2 * u) * n := by
      rw [← Nat.sub_mul]; congr 1; have := mem_Icc.mp hu; omega
    rw [hsub, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∀ r ∈ (Icc ((1 + u) * n) ((36 - u) * n)).erase m,
        invLin (((r : ℤ) - (m : ℤ) : ℤ) : ℚ) * (PowerSeries.X + PowerSeries.C (((r : ℤ) - (m : ℤ) : ℤ) : ℚ)) = 1 := fun r hr ↦ by
      rw [mul_comm]; exact mul_invLin (Int.cast_ne_zero.mpr (by have := (mem_erase.mp hr).1; omega))
    rw [Finset.prod_eq_one h1, mul_one]
  have hA : PowerSeries.C ((-1 : ℚ) ^ (27 * n)) * negPS ((fallPoly (m + 1) (27 * n) : Polynomial ℚ) : PowerSeries ℚ) =
      PowerSeries.C (((27 * n).factorial : ℚ)⁻¹) *
        (((∏ r ∈ Icc 1 (27 * n), (Polynomial.X - Polynomial.C (r : ℚ))).comp (Polynomial.X - Polynomial.C (m : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) := by
    rw [negPS_coe_poly, ← Polynomial.coe_C, ← Polynomial.coe_mul, ← Polynomial.coe_C, ← Polynomial.coe_mul]
    congr 1
    unfold fallPoly
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp, Polynomial.prod_comp]
    have hprod : ∏ r ∈ range (27 * n), ((Polynomial.X + Polynomial.C ((m + 1 + r : ℕ) : ℚ)).comp (-Polynomial.X)) =
        Polynomial.C ((-1 : ℚ) ^ (27 * n)) * ∏ r ∈ Icc 1 (27 * n), ((Polynomial.X - Polynomial.C (r : ℚ)).comp (Polynomial.X - Polynomial.C (m : ℚ))) := by
      have hbij : ∏ r ∈ range (27 * n), ((Polynomial.X + Polynomial.C ((m + 1 + r : ℕ) : ℚ)).comp (-Polynomial.X)) =
          ∏ r ∈ Icc 1 (27 * n), (-Polynomial.X + Polynomial.C ((m + r : ℕ) : ℚ)) := by
        refine prod_nbij (· + 1) (fun r hr ↦ mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (mem_range.mp hr)⟩)
          (fun _ _ _ _ h ↦ by dsimp at h; omega)
          (fun r hr ↦ ⟨r - 1, mem_range.mpr (by have := mem_Icc.mp hr; omega), by dsimp; have := mem_Icc.mp hr; omega⟩)
          (fun r _ ↦ by simp [add_assoc, add_comm 1 r])
      rw [hbij]
      have hterm : ∀ r ∈ Icc 1 (27 * n), -Polynomial.X + Polynomial.C ((m + r : ℕ) : ℚ) =
          Polynomial.C (-1 : ℚ) * ((Polynomial.X - Polynomial.C (r : ℚ)).comp (Polynomial.X - Polynomial.C (m : ℚ))) := fun r _ ↦ by
        simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add, map_add, map_neg, map_one]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
      simp [map_pow]
    rw [hprod]
    have hsign : (-1 : ℚ) ^ (27 * n) * (-1 : ℚ) ^ (27 * n) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    generalize (∏ r ∈ Icc 1 (27 * n), (Polynomial.X - Polynomial.C (r : ℚ)).comp (Polynomial.X - Polynomial.C (m : ℚ))) = P1
    calc Polynomial.C ((-1 : ℚ) ^ (27 * n)) * (Polynomial.C (((27 * n).factorial : ℚ)⁻¹) * (Polynomial.C ((-1 : ℚ) ^ (27 * n)) * P1))
        = Polynomial.C (((-1 : ℚ) ^ (27 * n) * (-1 : ℚ) ^ (27 * n)) * ((27 * n).factorial : ℚ)⁻¹) * P1 := by simp only [map_mul]; ring
      _ = _ := by rw [hsign, one_mul]
  have hB : ((fallPoly (37 * n - m + 1) (27 * n) : Polynomial ℚ) : PowerSeries ℚ) =
      PowerSeries.C (((27 * n).factorial : ℚ)⁻¹) *
        (((∏ r ∈ Icc (37 * n + 1) (64 * n), (Polynomial.X + Polynomial.C (r : ℚ))).comp (Polynomial.X - Polynomial.C (m : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) := by
    rw [← Polynomial.coe_C, ← Polynomial.coe_mul]
    congr 1; unfold fallPoly; congr 1
    rw [Polynomial.prod_comp]
    refine prod_nbij (fun r ↦ 37 * n + 1 + r)
      (fun r hr ↦ mem_Icc.mpr ⟨by omega, by have := mem_range.mp hr; omega⟩)
      (fun _ _ _ _ h ↦ by dsimp at h; omega)
      (fun r hr ↦ ⟨r - (37 * n + 1), mem_range.mpr (by have := mem_Icc.mp hr; omega), by dsimp; have := mem_Icc.mp hr; omega⟩)
      (fun r _ ↦ ?_)
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hcast : ((37 * n - m + 1 + r : ℕ) : ℚ) = ((37 * n + 1 + r : ℕ) : ℚ) - (m : ℚ) := by
      have : (37 * n - m + 1 + r) + m = 37 * n + 1 + r := by omega
      have hq : ((37 * n - m + 1 + r : ℕ) : ℚ) + (m : ℚ) = ((37 * n + 1 + r : ℕ) : ℚ) := by exact_mod_cast this
      linarith
    rw [hcast, map_sub]; ring
  have hL : PowerSeries.C (((37 * n : ℤ) - 2 * (m : ℤ) : ℤ) : ℚ) + PowerSeries.C 2 * PowerSeries.X =
      (((Polynomial.C ((37 * n : ℕ) : ℚ) + Polynomial.C 2 * Polynomial.X).comp (Polynomial.X - Polynomial.C (m : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) := by
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_C, Polynomial.coe_C,
      Polynomial.coe_C, Polynomial.coe_X]
    push_cast; simp only [map_sub, map_mul, map_ofNat]; ring
  unfold fPS P_n
  rw [mul_assoc, mul_assoc, mul_assoc, hblock_mul, hA, hB, hL]
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp, Polynomial.coe_mul,
    coe_poly_pow, Polynomial.coe_C, C_n, div_eq_mul_inv, mul_pow, ← map_pow]
  generalize ((((Polynomial.C ((37 * n : ℕ) : ℚ) + Polynomial.C 2 * Polynomial.X).comp (Polynomial.X - Polynomial.C (m : ℚ)) : Polynomial ℚ) : PowerSeries ℚ)) = pL
  generalize ((((∏ r ∈ Icc 1 (27 * n), (Polynomial.X - Polynomial.C (r : ℚ))).comp (Polynomial.X - Polynomial.C (m : ℚ)) : Polynomial ℚ) : PowerSeries ℚ)) = pA
  generalize ((((∏ r ∈ Icc (37 * n + 1) (64 * n), (Polynomial.X + Polynomial.C (r : ℚ))).comp (Polynomial.X - Polynomial.C (m : ℚ)) : Polynomial ℚ) : PowerSeries ℚ)) = pB
  generalize (∏ u ∈ Icc (1 : ℕ) 10, (((35 - 2 * u) * n).factorial : ℚ)) = c1
  generalize (((27 * n).factorial : ℚ)) = c2
  have hsc : PowerSeries.C ((c2 ^ 3)⁻¹) * (PowerSeries.C ((c2 ^ 3)⁻¹) * PowerSeries.C c1) = PowerSeries.C (c1 * (c2 ^ 6)⁻¹) := by
    rw [← map_mul, ← map_mul]; congr 1
    rw [← mul_assoc, ← mul_inv, ← pow_add, mul_comm]
  calc pL * (PowerSeries.C (c2⁻¹ ^ 3) * pA ^ 3 * (PowerSeries.C (c2⁻¹ ^ 3) * pB ^ 3 * PowerSeries.C c1))
      = (PowerSeries.C ((c2 ^ 3)⁻¹) * (PowerSeries.C ((c2 ^ 3)⁻¹) * PowerSeries.C c1)) * pL * pA ^ 3 * pB ^ 3 := by
        rw [inv_pow]; ring
    _ = PowerSeries.C (c1 * (c2 ^ 6)⁻¹) * pL * pA ^ 3 * pB ^ 3 := by rw [hsc]

lemma partial_fraction_poly {n : ℕ} (hn : 1 ≤ n) :
    P_n n = ∑ m ∈ Icc (2 * n) (35 * n), ∑ i ∈ Icc 1 (mu n m),
      Polynomial.C (cCoeff n i m) * (Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m - i) * Q_wo n m := by
  let R : Polynomial ℚ := ∑ m ∈ Icc (2 * n) (35 * n), ∑ i ∈ Icc 1 (mu n m),
    Polynomial.C (cCoeff n i m) * (Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m - i) * Q_wo n m
  change P_n n = R
  have hdvd_each : ∀ m ∈ Icc (2 * n) (35 * n), (Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m) ∣ P_n n - R := by
    intro m hm
    have hother : ∀ m' ∈ (Icc (2 * n) (35 * n)).erase m,
        (Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m) ∣
          ∑ i ∈ Icc 1 (mu n m'), Polynomial.C (cCoeff n i m') * (Polynomial.X + Polynomial.C (m' : ℚ)) ^ (mu n m' - i) * Q_wo n m' := by
      intro m' hm'
      have hne : m ≠ m' := (mem_erase.mp hm').1.symm
      have hQdiv : (Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m) ∣ Q_wo n m' := by
        have hq : Q_n n = (Polynomial.X + Polynomial.C (m' : ℚ)) ^ (mu n m') * Q_wo n m' := Q_n_eq_pow_mul_Q_wo n m'
        have hdvdQ : (Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m) ∣ Q_n n := by
          rw [Q_n_eq_pow_mul_Q_wo n m]; exact dvd_mul_right _ _
        rw [hq] at hdvdQ
        have hcop : IsCoprime (Polynomial.X + Polynomial.C (m : ℚ)) (Polynomial.X + Polynomial.C (m' : ℚ)) := by
          have hsub : (m : ℚ) - (m' : ℚ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
          refine ⟨Polynomial.C (((m : ℚ) - m')⁻¹), -Polynomial.C (((m : ℚ) - m')⁻¹), ?_⟩
          rw [← map_neg, show Polynomial.C (((m : ℚ) - m')⁻¹) * (Polynomial.X + Polynomial.C (m : ℚ)) +
              Polynomial.C (-((m : ℚ) - m')⁻¹) * (Polynomial.X + Polynomial.C (m' : ℚ)) =
              Polynomial.C ((((m : ℚ) - m')⁻¹) * ((m : ℚ) - m')) by simp only [map_neg, map_mul, map_sub]; ring]
          rw [inv_mul_cancel₀ hsub, map_one]
        exact (hcop.pow (m := mu n m) (n := mu n m')).dvd_of_dvd_mul_left hdvdQ
      exact Finset.dvd_sum fun _ _ ↦ dvd_mul_of_dvd_right hQdiv _
    have hRsplit : R = (∑ i ∈ Icc 1 (mu n m), Polynomial.C (cCoeff n i m) * (Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m - i) * Q_wo n m) +
        ∑ m' ∈ (Icc (2 * n) (35 * n)).erase m, ∑ i ∈ Icc 1 (mu n m'),
          Polynomial.C (cCoeff n i m') * (Polynomial.X + Polynomial.C (m' : ℚ)) ^ (mu n m' - i) * Q_wo n m' :=
      (Finset.add_sum_erase _ _ hm).symm
    rw [hRsplit, sub_add_eq_sub_sub]
    refine dvd_sub ?_ (Finset.dvd_sum hother)
    have hsum_eq : ∑ i ∈ Icc 1 (mu n m), Polynomial.C (cCoeff n i m) * (Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m - i) * Q_wo n m =
        ((PowerSeries.trunc (mu n m) (fPS n m)).comp (Polynomial.X + Polynomial.C (m : ℚ))) * Q_wo n m := by
      rw [← Finset.sum_mul]; congr 1
      have htrunc : PowerSeries.trunc (mu n m) (fPS n m) =
          ∑ d ∈ range (mu n m), Polynomial.C (PowerSeries.coeff d (fPS n m)) * Polynomial.X ^ d := by
        ext d
        rw [PowerSeries.coeff_trunc, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · rw [Finset.sum_eq_single d]
          · simp
          · intro k _ hkd; rw [if_neg (Ne.symm hkd)]
          · intro hnot; exact absurd (mem_range.mpr h) hnot
        · exact (Finset.sum_eq_zero fun k hk ↦ by rw [if_neg]; have := mem_range.mp hk; omega).symm
      rw [htrunc, Polynomial.sum_comp]
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      refine Finset.sum_nbij' (fun i ↦ mu n m - i) (fun d ↦ mu n m - d) ?_ ?_ ?_ ?_ ?_
      · intro i hi; rw [mem_Icc] at hi; exact mem_range.mpr (by omega)
      · intro d hd; rw [mem_range] at hd; exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i hi; rw [mem_Icc] at hi; omega
      · intro d hd; rw [mem_range] at hd; omega
      · intro i hi; simp [cCoeff, mem_Icc.mp hi]
    rw [hsum_eq]
    set Δ : Polynomial ℚ := P_n n - ((PowerSeries.trunc (mu n m) (fPS n m)).comp (Polynomial.X + Polynomial.C (m : ℚ))) * Q_wo n m
    have hshift : Polynomial.X ^ (mu n m) ∣ Δ.comp (Polynomial.X - Polynomial.C (m : ℚ)) := by
      rw [Polynomial.X_pow_dvd_iff]
      intro k hk
      rw [← Polynomial.coeff_coe]
      have hcomp_id1 : (Polynomial.X + Polynomial.C (m : ℚ)).comp (Polynomial.X - Polynomial.C (m : ℚ)) = Polynomial.X := by
        rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]; ring
      have hcomp_eq : ((Δ.comp (Polynomial.X - Polynomial.C (m : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) =
          (fPS n m - ((PowerSeries.trunc (mu n m) (fPS n m) : Polynomial ℚ) : PowerSeries ℚ)) *
            (((Q_wo n m).comp (Polynomial.X - Polynomial.C (m : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) := by
        dsimp [Δ]
        rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.comp_assoc, hcomp_id1,
          Polynomial.comp_X, Polynomial.coe_sub, Polynomial.coe_mul, ← fPS_mul_Q_wo_comp (mem_Icc.mp hm).2]
        ring
      rw [hcomp_eq, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp1 : p.1 < mu n m := by have := mem_antidiagonal.mp hp; omega
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hp1, sub_self, zero_mul]
    obtain ⟨q, hq⟩ := hshift
    have hback := congrArg (fun p : Polynomial ℚ ↦ p.comp (Polynomial.X + Polynomial.C (m : ℚ))) hq
    have hcomp_id2 : (Polynomial.X - Polynomial.C (m : ℚ)).comp (Polynomial.X + Polynomial.C (m : ℚ)) = Polynomial.X := by
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]; ring
    rw [Polynomial.comp_assoc, hcomp_id2, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hback
    exact ⟨q.comp (Polynomial.X + Polynomial.C (m : ℚ)), hback⟩
  have hQ_dvd : Q_n n ∣ P_n n - R := by
    rw [Q_n_eq_prod_pow hn]
    refine Finset.prod_dvd_of_coprime ?_ hdvd_each
    intro m₁ _ m₂ _ hne
    have hsub : (m₁ : ℚ) - (m₂ : ℚ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
    have hcop : IsCoprime (Polynomial.X + Polynomial.C (m₁ : ℚ)) (Polynomial.X + Polynomial.C (m₂ : ℚ)) := by
      refine ⟨Polynomial.C (((m₁ : ℚ) - m₂)⁻¹), -Polynomial.C (((m₁ : ℚ) - m₂)⁻¹), ?_⟩
      rw [show Polynomial.C (((m₁ : ℚ) - m₂)⁻¹) * (Polynomial.X + Polynomial.C (m₁ : ℚ)) +
          -Polynomial.C (((m₁ : ℚ) - m₂)⁻¹) * (Polynomial.X + Polynomial.C (m₂ : ℚ)) =
          Polynomial.C ((((m₁ : ℚ) - m₂)⁻¹) * ((m₁ : ℚ) - m₂)) by simp only [map_mul, map_sub]; ring]
      rw [inv_mul_cancel₀ hsub, map_one]
    exact hcop.pow
  have hdegR : R.natDegree < (Q_n n).natDegree := by
    rw [natDegree_Q_n]
    have hle : R.natDegree ≤ 240 * n + 9 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ ↦
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
      have hi1 := (mem_Icc.mp hi).1
      have himu := (mem_Icc.mp hi).2
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (cCoeff n i m) * (Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m - i)) (q := Q_wo n m)
      have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (cCoeff n i m)) (q := (Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m - i))
      have h3 : ((Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m - i)).natDegree ≤ mu n m - i :=
        (Polynomial.natDegree_pow_le).trans (by rw [Polynomial.natDegree_X_add_C, mul_one])
      have h4 := natDegree_Q_wo n m
      simp only [Polynomial.natDegree_C, zero_add] at h2
      omega
    omega
  have hdegP : (P_n n).natDegree < (Q_n n).natDegree := by
    rw [natDegree_Q_n]; have := natDegree_P_n_le n; omega
  have hdeg_diff : (P_n n - R).natDegree < (Q_n n).natDegree :=
    lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hdegP hdegR)
  by_contra hne
  have hsub_ne : P_n n - R ≠ 0 := sub_ne_zero.mpr hne
  exact absurd (Polynomial.natDegree_le_of_dvd hQ_dvd hsub_ne) (not_le_of_gt hdeg_diff)

lemma sum_cCoeff_one {n : ℕ} (hn : 1 ≤ n) : ∑ m ∈ Icc (2 * n) (35 * n), cCoeff n 1 m = 0 := by
  have h := congrArg (fun p : Polynomial ℚ ↦ p.coeff (240 * n + 9)) (partial_fraction_poly hn)
  have hL : (P_n n).coeff (240 * n + 9) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by have := natDegree_P_n_le n; omega)
  rw [hL, Polynomial.finsetSum_coeff] at h
  rw [h]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Polynomial.finsetSum_coeff]
  have hmu1 : 1 ≤ mu n m := (mu_pos_iff hn).mpr (mem_Icc.mp hm)
  symm
  rw [Finset.sum_eq_single 1]
  · have hmon : ((Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m - 1) * Q_wo n m).Monic :=
      ((Polynomial.monic_X_add_C _).pow _).mul (Q_wo_monic n m)
    have hdeg : ((Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m - 1) * Q_wo n m).natDegree = 240 * n + 9 := by
      rw [((Polynomial.monic_X_add_C _).pow _).natDegree_mul (Q_wo_monic n m),
        Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      have := natDegree_Q_wo n m; omega
    rw [mul_assoc, Polynomial.coeff_C_mul, ← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff, mul_one]
  · intro i hi hi1
    have hi2 : 2 ≤ i := by have := (mem_Icc.mp hi).1; omega
    have himu := (mem_Icc.mp hi).2
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (cCoeff n i m) * (Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m - i)) (q := Q_wo n m)
    have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (cCoeff n i m)) (q := (Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m - i))
    have h3 : ((Polynomial.X + Polynomial.C (m : ℚ)) ^ (mu n m - i)).natDegree ≤ mu n m - i :=
      (Polynomial.natDegree_pow_le).trans (by rw [Polynomial.natDegree_X_add_C, mul_one])
    have h4 := natDegree_Q_wo n m
    simp only [Polynomial.natDegree_C, zero_add] at h2
    omega
  · intro hnot; exact absurd (mem_Icc.mpr ⟨le_rfl, hmu1⟩) hnot

lemma P_n_antisymm (n : ℕ) : (P_n n).comp (-Polynomial.X - Polynomial.C ((37 * n : ℕ) : ℚ)) = -P_n n := by
  unfold P_n
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp, Polynomial.pow_comp,
    Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.X_comp]
  have hL : Polynomial.C ((37 * n : ℕ) : ℚ) + Polynomial.C 2 * (-Polynomial.X - Polynomial.C ((37 * n : ℕ) : ℚ)) =
      -(Polynomial.C ((37 * n : ℕ) : ℚ) + Polynomial.C 2 * Polynomial.X) := by
    rw [map_ofNat Polynomial.C 2]; ring
  have h1 : ∏ m ∈ Icc 1 (27 * n), (-Polynomial.X - Polynomial.C ((37 * n : ℕ) : ℚ) - Polynomial.C (m : ℚ)) =
      Polynomial.C ((-1 : ℚ) ^ (27 * n)) * ∏ m ∈ Icc (37 * n + 1) (64 * n), (Polynomial.X + Polynomial.C (m : ℚ)) := by
    have hbij : ∏ m ∈ Icc 1 (27 * n), (-Polynomial.X - Polynomial.C ((37 * n : ℕ) : ℚ) - Polynomial.C (m : ℚ)) =
        ∏ k ∈ Icc (37 * n + 1) (64 * n), (Polynomial.C (-1 : ℚ) * (Polynomial.X + Polynomial.C (k : ℚ))) := by
      refine prod_nbij' (fun m ↦ 37 * n + m) (fun k ↦ k - 37 * n)
        (fun m hm ↦ mem_Icc.mpr ⟨by have := mem_Icc.mp hm; omega, by have := mem_Icc.mp hm; omega⟩)
        (fun k hk ↦ mem_Icc.mpr ⟨by have := mem_Icc.mp hk; omega, by have := mem_Icc.mp hk; omega⟩)
        (fun m _ ↦ by omega)
        (fun k hk ↦ by have := mem_Icc.mp hk; omega)
        (fun m _ ↦ by simp only [Nat.cast_add, map_add, map_neg, map_one]; ring)
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp only [show 64 * n + 1 - (37 * n + 1) = 27 * n by omega, map_pow]
  have h2 : ∏ m ∈ Icc (37 * n + 1) (64 * n), (-Polynomial.X - Polynomial.C ((37 * n : ℕ) : ℚ) + Polynomial.C (m : ℚ)) =
      Polynomial.C ((-1 : ℚ) ^ (27 * n)) * ∏ m ∈ Icc 1 (27 * n), (Polynomial.X - Polynomial.C (m : ℚ)) := by
    have hbij : ∏ m ∈ Icc (37 * n + 1) (64 * n), (-Polynomial.X - Polynomial.C ((37 * n : ℕ) : ℚ) + Polynomial.C (m : ℚ)) =
        ∏ k ∈ Icc 1 (27 * n), (Polynomial.C (-1 : ℚ) * (Polynomial.X - Polynomial.C (k : ℚ))) := by
      refine prod_nbij' (fun m ↦ m - 37 * n) (fun k ↦ 37 * n + k)
        (fun m hm ↦ mem_Icc.mpr ⟨by have := mem_Icc.mp hm; omega, by have := mem_Icc.mp hm; omega⟩)
        (fun k hk ↦ mem_Icc.mpr ⟨by have := mem_Icc.mp hk; omega, by have := mem_Icc.mp hk; omega⟩)
        (fun m hm ↦ by have := mem_Icc.mp hm; omega)
        (fun k _ ↦ by omega)
        (fun m hm ↦ by
          have h37 : 37 * n ≤ m := by have := (mem_Icc.mp hm).1; omega
          have : (m : ℚ) = ((37 * n : ℕ) : ℚ) + ((m - 37 * n : ℕ) : ℚ) := by exact_mod_cast (by omega : m = 37 * n + (m - 37 * n))
          rw [this, map_add]; simp only [map_neg, map_one]; ring)
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp only [show 27 * n + 1 - 1 = 27 * n by omega, map_pow]
  rw [hL, h1, h2, mul_pow, mul_pow]
  have hs : (Polynomial.C ((-1 : ℚ) ^ (27 * n))) ^ 3 * (Polynomial.C ((-1 : ℚ) ^ (27 * n))) ^ 3 = 1 := by
    rw [← map_pow, ← map_mul, ← pow_mul, ← pow_add, ← two_mul, pow_mul]; norm_num
  calc Polynomial.C (C_n n) * -(Polynomial.C ((37 * n : ℕ) : ℚ) + Polynomial.C 2 * Polynomial.X) *
        (Polynomial.C ((-1 : ℚ) ^ (27 * n)) ^ 3 * (∏ m ∈ Icc (37 * n + 1) (64 * n), (Polynomial.X + Polynomial.C (m : ℚ))) ^ 3) *
        (Polynomial.C ((-1 : ℚ) ^ (27 * n)) ^ 3 * (∏ m ∈ Icc 1 (27 * n), (Polynomial.X - Polynomial.C (m : ℚ))) ^ 3)
      = -(Polynomial.C (C_n n) * (Polynomial.C ((37 * n : ℕ) : ℚ) + Polynomial.C 2 * Polynomial.X) *
          (∏ m ∈ Icc 1 (27 * n), (Polynomial.X - Polynomial.C (m : ℚ))) ^ 3 *
          (∏ m ∈ Icc (37 * n + 1) (64 * n), (Polynomial.X + Polynomial.C (m : ℚ))) ^ 3) *
        ((Polynomial.C ((-1 : ℚ) ^ (27 * n))) ^ 3 * (Polynomial.C ((-1 : ℚ) ^ (27 * n))) ^ 3) := by ring
    _ = _ := by rw [hs, mul_one]

lemma Q_wo_symm {n m : ℕ} (hm : m ≤ 35 * n) :
    (Q_wo n m).comp (-Polynomial.X - Polynomial.C ((37 * n : ℕ) : ℚ)) =
      Polynomial.C ((-1 : ℚ) ^ (mu n m)) * Q_wo n (37 * n - m) := by
  have hQn : (Q_n n).comp (-Polynomial.X - Polynomial.C ((37 * n : ℕ) : ℚ)) = Q_n n := by
    unfold Q_n
    simp only [Polynomial.prod_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hblock : ∀ u ∈ Icc (1 : ℕ) 10,
        ∏ r ∈ Icc ((1 + u) * n) ((36 - u) * n), (-Polynomial.X - Polynomial.C ((37 * n : ℕ) : ℚ) + Polynomial.C (r : ℚ)) =
        Polynomial.C ((-1 : ℚ) ^ ((35 - 2 * u) * n + 1)) *
          ∏ r ∈ Icc ((1 + u) * n) ((36 - u) * n), (Polynomial.X + Polynomial.C (r : ℚ)) := fun u hu ↦ by
      have h1 : (1 + u) * n + (36 - u) * n = 37 * n := by rw [← add_mul]; congr 1; have := mem_Icc.mp hu; omega
      have hbij : ∏ r ∈ Icc ((1 + u) * n) ((36 - u) * n), (-Polynomial.X - Polynomial.C ((37 * n : ℕ) : ℚ) + Polynomial.C (r : ℚ)) =
          ∏ r ∈ Icc ((1 + u) * n) ((36 - u) * n), (Polynomial.C (-1 : ℚ) * (Polynomial.X + Polynomial.C (r : ℚ))) := by
        refine prod_nbij' (fun r ↦ 37 * n - r) (fun r ↦ 37 * n - r)
          (fun r hr ↦ mem_Icc.mpr ⟨by have := mem_Icc.mp hr; omega, by have := mem_Icc.mp hr; omega⟩)
          (fun r hr ↦ mem_Icc.mpr ⟨by have := mem_Icc.mp hr; omega, by have := mem_Icc.mp hr; omega⟩)
          (fun r hr ↦ by have := mem_Icc.mp hr; omega)
          (fun r hr ↦ by have := mem_Icc.mp hr; omega)
          (fun r hr ↦ by
            have hle : r ≤ 37 * n := by have := (mem_Icc.mp hr).2; omega
            have hcast : ((37 * n : ℕ) : ℚ) = (r : ℚ) + ((37 * n - r : ℕ) : ℚ) := by exact_mod_cast (by omega : 37 * n = r + (37 * n - r))
            rw [hcast, map_add]; simp only [map_neg, map_one]; ring)
      rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
      have hcard : (36 - u) * n + 1 - (1 + u) * n = (35 - 2 * u) * n + 1 := by
        have hle : (1 + u) * n ≤ (36 - u) * n := Nat.mul_le_mul_right n (by have := mem_Icc.mp hu; omega)
        have hsub : (36 - u) * n - (1 + u) * n = (35 - 2 * u) * n := by rw [← Nat.sub_mul]; congr 1; have := mem_Icc.mp hu; omega
        omega
      rw [hcard, map_pow]
    rw [Finset.prod_congr rfl hblock, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    have hsum_even : ∑ u ∈ Icc (1 : ℕ) 10, ((35 - 2 * u) * n + 1) = 2 * (120 * n + 5) := by
      rw [show Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]; simp; omega
    rw [hsum_even, pow_mul]; norm_num
  have h1 := congrArg (fun p : Polynomial ℚ ↦ p.comp (-Polynomial.X - Polynomial.C ((37 * n : ℕ) : ℚ))) (Q_n_eq_pow_mul_Q_wo n m)
  rw [hQn, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp] at h1
  have hlin : -Polynomial.X - Polynomial.C ((37 * n : ℕ) : ℚ) + Polynomial.C (m : ℚ) =
      Polynomial.C (-1 : ℚ) * (Polynomial.X + Polynomial.C ((37 * n - m : ℕ) : ℚ)) := by
    have hcast : ((37 * n : ℕ) : ℚ) = (m : ℚ) + ((37 * n - m : ℕ) : ℚ) := by exact_mod_cast (by omega : 37 * n = m + (37 * n - m))
    rw [hcast, map_add]; simp only [map_neg, map_one]; ring
  rw [hlin, mul_pow, ← map_pow] at h1
  rw [Q_n_eq_pow_mul_Q_wo n (37 * n - m), mu_symm n m hm] at h1
  have hne : (Polynomial.X + Polynomial.C ((37 * n - m : ℕ) : ℚ)) ^ (mu n m) ≠ 0 :=
    ((Polynomial.monic_X_add_C _).pow _).ne_zero
  have h2 : (Polynomial.X + Polynomial.C ((37 * n - m : ℕ) : ℚ)) ^ (mu n m) * Q_wo n (37 * n - m) =
      (Polynomial.X + Polynomial.C ((37 * n - m : ℕ) : ℚ)) ^ (mu n m) *
        (Polynomial.C ((-1 : ℚ) ^ (mu n m)) * (Q_wo n m).comp (-Polynomial.X - Polynomial.C ((37 * n : ℕ) : ℚ))) := by
    rw [h1]; ring
  have h3 := mul_left_cancel₀ hne h2
  have hs : Polynomial.C ((-1 : ℚ) ^ (mu n m)) * Polynomial.C ((-1 : ℚ) ^ (mu n m)) = 1 := by
    rw [← map_mul, ← pow_add, ← two_mul, pow_mul]; norm_num
  calc (Q_wo n m).comp (-Polynomial.X - Polynomial.C ((37 * n : ℕ) : ℚ))
      = Polynomial.C ((-1 : ℚ) ^ (mu n m)) * (Polynomial.C ((-1 : ℚ) ^ (mu n m)) * (Q_wo n m).comp (-Polynomial.X - Polynomial.C ((37 * n : ℕ) : ℚ))) := by
        rw [← mul_assoc, hs, one_mul]
    _ = Polynomial.C ((-1 : ℚ) ^ (mu n m)) * Q_wo n (37 * n - m) := by rw [← h3]

lemma cCoeff_symm {n i m : ℕ} (hlo : 2 * n ≤ m) (hm : m ≤ 35 * n) :
    cCoeff n i (37 * n - m) = (-1 : ℚ) ^ (i + 1) * cCoeff n i m := by
  unfold cCoeff
  rw [mu_symm n m hm]
  split_ifs with h
  · have hQ_inv : (((Q_wo n (37 * n - m)).comp (Polynomial.X - Polynomial.C ((37 * n - m : ℕ) : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) *
        (∏ u ∈ Icc (1 : ℕ) 10, ∏ r ∈ (Icc ((1 + u) * n) ((36 - u) * n)).erase (37 * n - m),
          invLin (((r : ℤ) - ((37 * n - m : ℕ) : ℤ) : ℤ) : ℚ)) = 1 := by
      unfold Q_wo
      simp only [Polynomial.prod_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, coe_poly_prod]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun u _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun r hr ↦ ?_
      have hlin : (((Polynomial.X - Polynomial.C ((37 * n - m : ℕ) : ℚ) + Polynomial.C (r : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) =
          PowerSeries.X + PowerSeries.C (((r : ℤ) - ((37 * n - m : ℕ) : ℤ) : ℤ) : ℚ) := by
        rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, Polynomial.coe_C,
          Int.cast_sub, Int.cast_natCast, Int.cast_natCast, map_sub]
        ring
      rw [hlin]
      exact mul_invLin (Int.cast_ne_zero.mpr (by have := (mem_erase.mp hr).1; omega))
    have hf_eq : fPS n (37 * n - m) = PowerSeries.C (-(-1 : ℚ) ^ (mu n m)) * negPS (fPS n m) := by
      have hmul : (fPS n (37 * n - m)) *
          (((Q_wo n (37 * n - m)).comp (Polynomial.X - Polynomial.C ((37 * n - m : ℕ) : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) =
          (PowerSeries.C (-(-1 : ℚ) ^ (mu n m)) * negPS (fPS n m)) *
          (((Q_wo n (37 * n - m)).comp (Polynomial.X - Polynomial.C ((37 * n - m : ℕ) : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) := by
        rw [fPS_mul_Q_wo_comp (by omega : 37 * n - m ≤ 35 * n)]
        have hcomp_id : (-Polynomial.X - Polynomial.C ((37 * n : ℕ) : ℚ)).comp (Polynomial.X - Polynomial.C ((37 * n - m : ℕ) : ℚ)) =
            (Polynomial.X - Polynomial.C (m : ℚ)).comp (-Polynomial.X) := by
          simp only [Polynomial.sub_comp, Polynomial.neg_comp, Polynomial.X_comp, Polynomial.C_comp]
          have hcast : ((37 * n : ℕ) : ℚ) = (m : ℚ) + ((37 * n - m : ℕ) : ℚ) := by exact_mod_cast (by omega : 37 * n = m + (37 * n - m))
          rw [hcast, map_add]; ring
        have hP' : (((P_n n).comp (Polynomial.X - Polynomial.C ((37 * n - m : ℕ) : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) =
            -negPS (((P_n n).comp (Polynomial.X - Polynomial.C (m : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) := by
          rw [negPS_coe_poly, ← Polynomial.coe_neg]
          congr 1
          have := congrArg (fun p : Polynomial ℚ ↦ p.comp (Polynomial.X - Polynomial.C ((37 * n - m : ℕ) : ℚ))) (P_n_antisymm n)
          rw [Polynomial.comp_assoc, hcomp_id, ← Polynomial.comp_assoc, Polynomial.neg_comp] at this
          exact neg_eq_iff_eq_neg.mp this.symm
        have hQ' : (((Q_wo n (37 * n - m)).comp (Polynomial.X - Polynomial.C ((37 * n - m : ℕ) : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) =
            PowerSeries.C ((-1 : ℚ) ^ (mu n m)) * negPS (((Q_wo n m).comp (Polynomial.X - Polynomial.C (m : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) := by
          rw [negPS_coe_poly, ← Polynomial.coe_C, ← Polynomial.coe_mul]
          congr 1
          have := congrArg (fun p : Polynomial ℚ ↦ p.comp (Polynomial.X - Polynomial.C ((37 * n - m : ℕ) : ℚ))) (Q_wo_symm hm)
          rw [Polynomial.comp_assoc, hcomp_id, ← Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp] at this
          have hs : Polynomial.C ((-1 : ℚ) ^ (mu n m)) * Polynomial.C ((-1 : ℚ) ^ (mu n m)) = 1 := by
            rw [← map_mul, ← pow_add, ← two_mul, pow_mul]; norm_num
          calc (Q_wo n (37 * n - m)).comp (Polynomial.X - Polynomial.C ((37 * n - m : ℕ) : ℚ))
              = Polynomial.C ((-1 : ℚ) ^ (mu n m)) * (Polynomial.C ((-1 : ℚ) ^ (mu n m)) * (Q_wo n (37 * n - m)).comp (Polynomial.X - Polynomial.C ((37 * n - m : ℕ) : ℚ))) := by
                rw [← mul_assoc, hs, one_mul]
            _ = _ := by rw [← this]
        rw [hP', hQ', ← fPS_mul_Q_wo_comp hm, negPS_mul]
        have hs : PowerSeries.C (-(-1 : ℚ) ^ (mu n m)) * PowerSeries.C ((-1 : ℚ) ^ (mu n m)) = -1 := by
          rw [← map_mul, neg_mul, ← pow_add, ← two_mul, pow_mul]; norm_num
        generalize negPS (fPS n m) = f1
        generalize negPS (((Q_wo n m).comp (Polynomial.X - Polynomial.C (m : ℚ)) : Polynomial ℚ) : PowerSeries ℚ) = q1
        calc -(f1 * q1) = (-1) * (f1 * q1) := by ring
          _ = (PowerSeries.C (-(-1 : ℚ) ^ (mu n m)) * PowerSeries.C ((-1 : ℚ) ^ (mu n m))) * (f1 * q1) := by rw [hs]
          _ = PowerSeries.C (-(-1 : ℚ) ^ (mu n m)) * f1 * (PowerSeries.C ((-1 : ℚ) ^ (mu n m)) * q1) := by ring
      calc fPS n (37 * n - m)
          = fPS n (37 * n - m) * 1 := (mul_one _).symm
        _ = (fPS n (37 * n - m) * (((Q_wo n (37 * n - m)).comp (Polynomial.X - Polynomial.C ((37 * n - m : ℕ) : ℚ)) : Polynomial ℚ) : PowerSeries ℚ)) * _ := by
            rw [← hQ_inv, mul_assoc]
        _ = (PowerSeries.C (-(-1 : ℚ) ^ (mu n m)) * negPS (fPS n m)) * 1 := by rw [hmul, mul_assoc, hQ_inv]
        _ = _ := mul_one _
    rw [hf_eq, PowerSeries.coeff_C_mul, coeff_negPS]
    have hsign : (-(-1 : ℚ) ^ (mu n m)) * (-1 : ℚ) ^ (mu n m - i) = (-1 : ℚ) ^ (i + 1) := by
      have h1 : (-1 : ℚ) ^ (mu n m) * (-1 : ℚ) ^ (mu n m - i) = (-1 : ℚ) ^ i := by
        rw [← pow_add, show mu n m + (mu n m - i) = 2 * (mu n m - i) + i by omega, pow_add, pow_mul]; norm_num
      rw [neg_mul, h1, pow_succ]; ring
    rw [← mul_assoc, hsign]
  · ring

lemma sum_cCoeff_even {n i : ℕ} (heven : Even i) : ∑ m ∈ Icc (2 * n) (35 * n), cCoeff n i m = 0 := by
  have h1 : ∑ m ∈ Icc (2 * n) (35 * n), cCoeff n i m = ∑ m ∈ Icc (2 * n) (35 * n), cCoeff n i (37 * n - m) :=
    Finset.sum_nbij' (fun m ↦ 37 * n - m) (fun m ↦ 37 * n - m)
      (fun m hm ↦ mem_Icc.mpr ⟨by have := mem_Icc.mp hm; omega, by have := mem_Icc.mp hm; omega⟩)
      (fun m hm ↦ mem_Icc.mpr ⟨by have := mem_Icc.mp hm; omega, by have := mem_Icc.mp hm; omega⟩)
      (fun m hm ↦ by have := mem_Icc.mp hm; omega)
      (fun m hm ↦ by have := mem_Icc.mp hm; omega)
      (fun m hm ↦ by rw [show 37 * n - (37 * n - m) = m by have := mem_Icc.mp hm; omega])
  have h2 : ∑ m ∈ Icc (2 * n) (35 * n), cCoeff n i (37 * n - m) = -∑ m ∈ Icc (2 * n) (35 * n), cCoeff n i m := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [cCoeff_symm (mem_Icc.mp hm).1 (mem_Icc.mp hm).2]
    obtain ⟨k, rfl⟩ := heven
    rw [show k + k + 1 = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
  linarith

/- ### Part 4: Denominator bound `D_B(n)` and prime cancellation `Φ(n)` -/

def D_B (n : ℕ) : ℕ :=
  (Nat.lcmUpto (35 * n)) ^ 3 * Nat.lcmUpto (34 * n) * (Nat.lcmUpto (33 * n)) ^ 8

lemma D_B_pos (n : ℕ) : 0 < D_B n := by
  unfold D_B
  have := Nat.lcmUpto_pos (35 * n)
  have := Nat.lcmUpto_pos (34 * n)
  have := Nat.lcmUpto_pos (33 * n)
  positivity

lemma fPS_denInt {n m : ℕ} (hlo : 2 * n ≤ m) (hhi : m ≤ 35 * n) :
    DenInt (Nat.lcmUpto (33 * n)) (10 - mu n m) (fPS n m) := by
  unfold fPS
  have hL : DenInt (Nat.lcmUpto (33 * n)) 0
      (PowerSeries.C (((37 * n : ℤ) - 2 * (m : ℤ) : ℤ) : ℚ) + PowerSeries.C 2 * PowerSeries.X) :=
    (DenInt.C_int _ _).add (by simpa using (DenInt.C_int _ (2 : ℤ)).mul (DenInt.X _))
  have hA : DenInt (Nat.lcmUpto (33 * n)) 0
      (PowerSeries.C ((-1 : ℚ) ^ (27 * n)) * negPS ((fallPoly (m + 1) (27 * n) : Polynomial ℚ) : PowerSeries ℚ)) := by
    have hs : (-1 : ℚ) ^ (27 * n) = (((-1 : ℤ) ^ (27 * n) : ℤ) : ℚ) := by push_cast; rfl
    rw [hs]
    simpa using (DenInt.C_int _ ((-1 : ℤ) ^ (27 * n))).mul (fallPoly_denInt (a := m + 1) (by omega) (by omega : 27 * n ≤ 33 * n)).negPS
  have hB : DenInt (Nat.lcmUpto (33 * n)) 0
      ((fallPoly (37 * n - m + 1) (27 * n) : Polynomial ℚ) : PowerSeries ℚ) :=
    fallPoly_denInt (by omega) (by omega : 27 * n ≤ 33 * n)
  have hC : DenInt (Nat.lcmUpto (33 * n)) (10 - mu n m)
      (∏ u ∈ Icc (1 : ℕ) 10, blockPS ((1 + u) * n) ((36 - u) * n) m) := by
    have hsum_k : ∑ u ∈ Icc (1 : ℕ) 10, (if (1 + u) * n ≤ m ∧ m ≤ (36 - u) * n then 0 else 1) = 10 - mu n m := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
      have hpart := Finset.card_filter_add_card_filter_not (s := Icc (1 : ℕ) 10) (p := fun u ↦ (1 + u) * n ≤ m ∧ m ≤ (36 - u) * n)
      simp only [Nat.card_Icc, show 10 + 1 - 1 = 10 by decide] at hpart
      unfold mu; omega
    rw [← hsum_k]
    refine DenInt.prod fun u hu ↦ blockPS_denInt (Nat.mul_le_mul_right n (by have := mem_Icc.mp hu; omega)) fun r hr ↦ ?_
    have hr_mem := mem_Icc.mp (mem_of_mem_erase hr)
    have h1 : 2 * n ≤ (1 + u) * n := Nat.mul_le_mul_right n (by have := (mem_Icc.mp hu).1; omega)
    have h2 : (36 - u) * n ≤ 35 * n := Nat.mul_le_mul_right n (by have := (mem_Icc.mp hu).1; omega)
    omega
  simpa using (((hL.mul (hA.pow 3)).mul (hB.pow 3)).mul hC)

lemma cCoeff_denInt {n i m : ℕ} (hlo : 2 * n ≤ m) (hhi : m ≤ 35 * n) (hi1 : 1 ≤ i) (hi10 : i ≤ 10) :
    ∃ z : ℤ, ((Nat.lcmUpto (33 * n) : ℚ) ^ (10 - i)) * cCoeff n i m = z := by
  unfold cCoeff
  split_ifs with h
  · obtain ⟨z, hz⟩ := fPS_denInt hlo hhi (mu n m - i)
    have hmu10 := mu_le_ten n m
    rw [show (mu n m - i) + (10 - mu n m) = 10 - i by omega] at hz
    exact ⟨z, hz⟩
  · exact ⟨0, by simp⟩

lemma fPS_valGe {n m p : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n) (hlo : 2 * n ≤ m) (hhi : m ≤ 35 * n)
    (hp2 : 91 * n < p ^ 2) :
    ValGe p (phi0 ((n : ℝ) / p) (((m + 27 * n : ℕ) : ℝ) / p) - (10 - (mu n m : ℤ))) (fPS n m) := by
  have hp0 : 0 < p := hp.out.pos
  have hL : ValGe p 0 (PowerSeries.C (((37 * n : ℤ) - 2 * (m : ℤ) : ℤ) : ℚ) + PowerSeries.C 2 * PowerSeries.X) := by
    refine (ValGe.C_int _).add ?_
    intro d
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs with h
    · subst h; right
      rw [mul_one, show (2 : ℚ) = ((2 : ℤ) : ℚ) by norm_num, padicValRat.of_int]; simp
    · left; simp
  have hfall_val : ∀ a : ℕ, 1 ≤ a → a + 27 * n - 1 < p ^ 2 →
      ValGe p (⌊((a + 27 * n - 1 : ℕ) : ℝ) / p⌋ - ⌊((a - 1 : ℕ) : ℝ) / p⌋ - ⌊((27 * n : ℕ) : ℝ) / p⌋)
        ((fallPoly a (27 * n) : Polynomial ℚ) : PowerSeries ℚ) := by
    intro a ha hlt
    unfold fallPoly
    rw [Polynomial.coe_mul, Polynomial.coe_C, coe_poly_prod]
    have hfac_ne : (((27 * n).factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hC := ValGe.C_rat (p := p) hfac_ne
    rw [padicValRat.inv, padicValRat.of_nat, padicValNat_factorial_of_lt_sq (by omega : 27 * n < p ^ 2)] at hC
    have hP : ValGe p (∑ r ∈ range (27 * n), (if p ∣ (a + r) then (1 : ℤ) else 0))
        (∏ r ∈ range (27 * n), ((Polynomial.X + Polynomial.C ((a + r : ℕ) : ℚ) : Polynomial ℚ) : PowerSeries ℚ)) :=
      ValGe.prod fun r hr ↦ by
        rw [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
        exact ValGe.X_add_nat (by omega) (by have := mem_range.mp hr; omega)
    have hsum : (∑ r ∈ range (27 * n), (if p ∣ (a + r) then (1 : ℤ) else 0)) =
        (((a + 27 * n - 1) / p : ℕ) : ℤ) - (((a - 1) / p : ℕ) : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hbij : ((range (27 * n)).filter fun r ↦ p ∣ a + r).card = ((Icc a (a + 27 * n - 1)).filter (p ∣ ·)).card :=
        Finset.card_nbij' (fun r ↦ a + r) (fun k ↦ k - a)
          (fun r hr ↦ by
            rw [mem_coe, mem_filter, mem_range] at hr
            rw [mem_coe, mem_filter, mem_Icc]; dsimp only; exact ⟨⟨by omega, by omega⟩, hr.2⟩)
          (fun k hk ↦ by
            rw [mem_coe, mem_filter, mem_Icc] at hk
            rw [mem_coe, mem_filter, mem_range]; dsimp only
            exact ⟨by omega, by rw [show a + (k - a) = k by omega]; exact hk.2⟩)
          (fun r _ ↦ by dsimp only; omega)
          (fun k hk ↦ by rw [mem_coe, mem_filter, mem_Icc] at hk; dsimp only; omega)
      rw [hbij, card_dvd_Icc hp0 ha (by omega)]
      have hle : (a - 1) / p ≤ (a + 27 * n - 1) / p := Nat.div_le_div_right (by omega)
      rw [Nat.cast_sub hle]
    have hmul := hC.mul hP
    rw [hsum] at hmul
    rw [floor_div_nat_eq hp0, floor_div_nat_eq hp0, floor_div_nat_eq hp0]
    exact hmul.mono (by omega)
  have hA : ValGe p (⌊((m + 27 * n : ℕ) : ℝ) / p⌋ - ⌊(m : ℝ) / p⌋ - ⌊((27 * n : ℕ) : ℝ) / p⌋)
      (PowerSeries.C ((-1 : ℚ) ^ (27 * n)) * negPS ((fallPoly (m + 1) (27 * n) : Polynomial ℚ) : PowerSeries ℚ)) := by
    have h1 := (hfall_val (m + 1) (by omega) (by omega)).negPS
    have hs : ValGe p 0 (PowerSeries.C ((-1 : ℚ) ^ (27 * n))) := by
      have : (-1 : ℚ) ^ (27 * n) = (((-1 : ℤ) ^ (27 * n) : ℤ) : ℚ) := by push_cast; rfl
      rw [this]; exact ValGe.C_int _
    simpa [show m + 1 + 27 * n - 1 = m + 27 * n by omega] using hs.mul h1
  have hB : ValGe p (⌊((64 * n - m : ℕ) : ℝ) / p⌋ - ⌊((37 * n - m : ℕ) : ℝ) / p⌋ - ⌊((27 * n : ℕ) : ℝ) / p⌋)
      ((fallPoly (37 * n - m + 1) (27 * n) : Polynomial ℚ) : PowerSeries ℚ) := by
    simpa [show 37 * n - m + 1 + 27 * n - 1 = 64 * n - m by omega] using hfall_val (37 * n - m + 1) (by omega) (by omega)
  have hC : ValGe p (∑ u ∈ Icc (1 : ℕ) 10,
        (⌊(((35 - 2 * u) * n : ℕ) : ℝ) / p⌋ - ⌊((((36 - u) * n : ℕ) : ℝ) - m) / p⌋ -
          ⌊((m : ℝ) - ((1 + u) * n : ℕ)) / p⌋ - if (1 + u) * n ≤ m ∧ m ≤ (36 - u) * n then 0 else 1))
      (∏ u ∈ Icc (1 : ℕ) 10, blockPS ((1 + u) * n) ((36 - u) * n) m) := by
    refine ValGe.prod fun u hu ↦ ?_
    unfold blockPS
    have hab : (1 + u) * n ≤ (36 - u) * n := Nat.mul_le_mul_right n (by have := mem_Icc.mp hu; omega)
    have hsub : (36 - u) * n - (1 + u) * n = (35 - 2 * u) * n := by rw [← Nat.sub_mul]; congr 1; have := mem_Icc.mp hu; omega
    have hfac_ne : ((((36 - u) * n - (1 + u) * n).factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1 := ValGe.C_rat (p := p) hfac_ne
    have h35 : (35 - 2 * u) * n ≤ 35 * n := Nat.mul_le_mul_right n (by have := mem_Icc.mp hu; omega)
    rw [padicValRat.of_nat, hsub, padicValNat_factorial_of_lt_sq (by omega)] at h1
    have h2 := ValGe.prod (p := p) (s := (Icc ((1 + u) * n) ((36 - u) * n)).erase m)
      (f := fun r ↦ invLin (((r : ℤ) - (m : ℤ) : ℤ) : ℚ))
      (B := fun r : ℕ ↦ -(if (p : ℤ) ∣ ((r : ℤ) - (m : ℤ)) then 1 else 0)) fun r hr ↦
        ValGe.invLin_int (by have := (mem_erase.mp hr).1; omega) (by
          have hr_mem := mem_Icc.mp (mem_of_mem_erase hr)
          have h36 : (36 - u) * n ≤ 35 * n := Nat.mul_le_mul_right n (by have := mem_Icc.mp hu; omega)
          omega)
    have hsum_neg : (∑ r ∈ (Icc ((1 + u) * n) ((36 - u) * n)).erase m, -(if (p : ℤ) ∣ ((r : ℤ) - (m : ℤ)) then (1 : ℤ) else 0)) =
        -((((Icc ((1 + u) * n) ((36 - u) * n)).erase m).filter fun r : ℕ ↦ (p : ℤ) ∣ ((r : ℤ) - (m : ℤ))).card : ℤ) := by
      rw [Finset.sum_neg_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hmul := h1.mul h2
    rw [hsum_neg, card_dvd_Icc_erase hp0 hab, ← floor_div_nat_eq hp0] at hmul
    rw [hsub]; exact hmul.mono (by split_ifs <;> omega)
  unfold fPS
  refine (((hL.mul (hA.pow 3)).mul (hB.pow 3)).mul hC).mono ?_
  have hsum_ind : ∑ u ∈ Icc (1 : ℕ) 10, (if (1 + u) * n ≤ m ∧ m ≤ (36 - u) * n then (0 : ℤ) else 1) = 10 - (mu n m : ℤ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hpart := Finset.card_filter_add_card_filter_not (s := Icc (1 : ℕ) 10) (p := fun u ↦ (1 + u) * n ≤ m ∧ m ≤ (36 - u) * n)
    simp only [Nat.card_Icc, show 10 + 1 - 1 = 10 by decide] at hpart
    have hpartZ : ((Icc (1 : ℕ) 10 |>.filter fun u ↦ (1 + u) * n ≤ m ∧ m ≤ (36 - u) * n).card : ℤ) +
        ((Icc (1 : ℕ) 10 |>.filter fun u ↦ ¬((1 + u) * n ≤ m ∧ m ≤ (36 - u) * n)).card : ℤ) = 10 := by
      exact_mod_cast hpart
    unfold mu; omega
  unfold phi0
  have he1 : (((m + 27 * n : ℕ) : ℝ) / p) - 27 * ((n : ℝ) / p) = (m : ℝ) / p := by push_cast; ring
  have he2 : 91 * ((n : ℝ) / p) - (((m + 27 * n : ℕ) : ℝ) / p) = ((64 * n - m : ℕ) : ℝ) / p := by
    rw [Nat.cast_sub (by omega : m ≤ 64 * n)]; push_cast; ring
  have he3 : 64 * ((n : ℝ) / p) - (((m + 27 * n : ℕ) : ℝ) / p) = ((37 * n - m : ℕ) : ℝ) / p := by
    rw [Nat.cast_sub (by omega : m ≤ 37 * n)]; push_cast; ring
  have he4 : 27 * ((n : ℝ) / p) = ((27 * n : ℕ) : ℝ) / p := by push_cast; ring
  have heu : ∀ u ∈ Icc (1 : ℕ) 10,
      ((35 - 2 * u : ℕ) : ℝ) * ((n : ℝ) / p) = (((35 - 2 * u) * n : ℕ) : ℝ) / p ∧
      (((m + 27 * n : ℕ) : ℝ) / p) - ((28 + u : ℕ) : ℝ) * ((n : ℝ) / p) = ((m : ℝ) - ((1 + u) * n : ℕ)) / p ∧
      ((63 - u : ℕ) : ℝ) * ((n : ℝ) / p) - (((m + 27 * n : ℕ) : ℝ) / p) = ((((36 - u) * n : ℕ) : ℝ) - m) / p := fun u hu ↦ by
    have hu10 := (mem_Icc.mp hu).2
    refine ⟨by push_cast; ring, ?_, ?_⟩
    · push_cast; ring
    · have : (63 - u : ℕ) = 27 + (36 - u) := by omega
      rw [this]; push_cast; ring
  rw [he1, he2, he3, he4]
  have hsum_eq : ∑ u ∈ Icc (1 : ℕ) 10,
      (⌊(((35 - 2 * u) * n : ℕ) : ℝ) / p⌋ - ⌊((((36 - u) * n : ℕ) : ℝ) - m) / p⌋ -
        ⌊((m : ℝ) - ((1 + u) * n : ℕ)) / p⌋ - if (1 + u) * n ≤ m ∧ m ≤ (36 - u) * n then 0 else 1) =
      (∑ u ∈ Icc (1 : ℕ) 10,
        (⌊((35 - 2 * u : ℕ) : ℝ) * ((n : ℝ) / p)⌋ - ⌊(((m + 27 * n : ℕ) : ℝ) / p) - ((28 + u : ℕ) : ℝ) * ((n : ℝ) / p)⌋ -
          ⌊((63 - u : ℕ) : ℝ) * ((n : ℝ) / p) - (((m + 27 * n : ℕ) : ℝ) / p)⌋)) - (10 - (mu n m : ℤ)) := by
    rw [Finset.sum_sub_distrib, hsum_ind]
    congr 1; refine Finset.sum_congr rfl fun u hu ↦ ?_
    obtain ⟨h1, h2, h3⟩ := heu u hu
    rw [h1, h2, h3]; ring
  rw [hsum_eq]; push_cast; ring_nf; omega

lemma D_B_mul_cCoeff_int {n i m : ℕ} (hlo : 2 * n ≤ m) (hhi : m ≤ 35 * n) (hi1 : 1 ≤ i) (hi10 : i ≤ 10) :
    ∃ z : ℤ, (D_B n : ℚ) * cCoeff n i m = z := by
  obtain ⟨z, hz⟩ := cCoeff_denInt hlo hhi hi1 hi10
  have hdvd : (Nat.lcmUpto (33 * n)) ^ (10 - i) ∣ D_B n := by
    unfold D_B
    have h33_34 := lcmUpto_dvd_of_le (by omega : 33 * n ≤ 34 * n)
    have h33_35 := lcmUpto_dvd_of_le (by omega : 33 * n ≤ 35 * n)
    have h1 : (Nat.lcmUpto (33 * n)) ^ (10 - i) ∣ (Nat.lcmUpto (33 * n)) ^ 9 := pow_dvd_pow _ (by omega)
    have h2 : (Nat.lcmUpto (33 * n)) ^ 9 ∣ Nat.lcmUpto (34 * n) * (Nat.lcmUpto (33 * n)) ^ 8 := by
      rw [show (9 : ℕ) = 1 + 8 by decide, pow_add, pow_one]
      exact mul_dvd_mul h33_34 dvd_rfl
    exact h1.trans (h2.trans (by rw [mul_assoc]; exact dvd_mul_left _ _))
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k * z, ?_⟩
  have hq : (D_B n : ℚ) = ((Nat.lcmUpto (33 * n) : ℚ) ^ (10 - i)) * (k : ℚ) := by exact_mod_cast hk
  rw [hq]; push_cast; rw [← hz]; ring

lemma D_B_mul_cCoeff_div_j_int {n i m j : ℕ} (hlo : 2 * n ≤ m) (hhi : m ≤ 35 * n)
    (hi1 : 1 ≤ i) (hi10 : i ≤ 10) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ∃ z : ℤ, (D_B n : ℚ) * (cCoeff n i m / (j : ℚ) ^ (i + 2)) = z := by
  by_cases himu : i ≤ mu n m
  · obtain ⟨z, hz⟩ := cCoeff_denInt hlo hhi hi1 hi10
    have hdvd : j ^ (i + 2) * (Nat.lcmUpto (33 * n)) ^ (10 - i) ∣ D_B n := by
      unfold D_B
      have h33_34 := lcmUpto_dvd_of_le (by omega : 33 * n ≤ 34 * n)
      have h34_35 := lcmUpto_dvd_of_le (by omega : 34 * n ≤ 35 * n)
      by_cases hi1' : i = 1
      · subst hi1'
        have hj35 : j ∣ Nat.lcmUpto (35 * n) := dvd_lcmUpto_of_le hj1 (by omega)
        rw [show 1 + 2 = 3 by decide, show 10 - 1 = 1 + 8 by decide, pow_add, pow_one]
        calc j ^ 3 * (Nat.lcmUpto (33 * n) * Nat.lcmUpto (33 * n) ^ 8)
            = j ^ 3 * Nat.lcmUpto (33 * n) * Nat.lcmUpto (33 * n) ^ 8 := by ring
          _ ∣ Nat.lcmUpto (35 * n) ^ 3 * Nat.lcmUpto (34 * n) * Nat.lcmUpto (33 * n) ^ 8 :=
              mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hj35 3) h33_34) dvd_rfl
      · by_cases hi2' : i = 2
        · subst hi2'
          have hm34 : m ≤ 34 * n := by by_contra h; exact absurd himu (by have := mu_le_of_gt.1 (by omega : 34 * n < m); omega)
          have hj34 : j ∣ Nat.lcmUpto (34 * n) := dvd_lcmUpto_of_le hj1 (by omega)
          have hj35 : j ∣ Nat.lcmUpto (35 * n) := hj34.trans h34_35
          rw [show 2 + 2 = 3 + 1 by decide, show 10 - 2 = 8 by decide, pow_add, pow_one]
          exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hj35 3) hj34) dvd_rfl
        · have hi3 : 3 ≤ i := by omega
          have hm33 : m ≤ 33 * n := by by_contra h; exact absurd himu (by have := mu_le_of_gt.2 (by omega : 33 * n < m); omega)
          have hj33 : j ∣ Nat.lcmUpto (33 * n) := dvd_lcmUpto_of_le hj1 (by omega)
          have hj34 : j ∣ Nat.lcmUpto (34 * n) := hj33.trans h33_34
          have hj35 : j ∣ Nat.lcmUpto (35 * n) := hj34.trans h34_35
          have hpow : j ^ (i + 2) * Nat.lcmUpto (33 * n) ^ (10 - i) ∣
              j ^ 3 * j * (Nat.lcmUpto (33 * n) ^ (i - 2) * Nat.lcmUpto (33 * n) ^ (10 - i)) := by
            rw [show i + 2 = 3 + 1 + (i - 2) by omega, pow_add, pow_add, pow_one, mul_assoc (j ^ 3 * j)]
            exact mul_dvd_mul_left _ (mul_dvd_mul_right (pow_dvd_pow_of_dvd hj33 _) _)
          rw [← pow_add, show (i - 2) + (10 - i) = 8 by omega] at hpow
          exact hpow.trans (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hj35 3) hj34) dvd_rfl)
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k * z, ?_⟩
    have hjq : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq : (D_B n : ℚ) = ((j : ℚ) ^ (i + 2) * (Nat.lcmUpto (33 * n) : ℚ) ^ (10 - i)) * (k : ℚ) := by exact_mod_cast hk
    rw [hq]; push_cast; rw [← hz]; field_simp [hjq]
  · have h0 : cCoeff n i m = 0 := by unfold cCoeff; rw [if_neg]; omega
    exact ⟨0, by simp [h0]⟩

lemma padicValInt_D_B_ge {n p : ℕ} [hp : Fact p.Prime] (hp33 : p ≤ 33 * n) :
    12 ≤ padicValNat p (D_B n) := by
  have hp0 : 0 < p := hp.out.pos
  have h1 : p ∣ Nat.lcmUpto (33 * n) := dvd_lcmUpto_of_le hp0 hp33
  have h2 : p ∣ Nat.lcmUpto (34 * n) := h1.trans (lcmUpto_dvd_of_le (by omega))
  have h3 : p ∣ Nat.lcmUpto (35 * n) := h2.trans (lcmUpto_dvd_of_le (by omega))
  have hdvd : p ^ 12 ∣ D_B n := by
    unfold D_B
    rw [show (12 : ℕ) = 3 + 1 + 8 by decide, pow_add, pow_add, pow_one]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h3 3) h2) (pow_dvd_pow_of_dvd h1 8)
  exact (padicValNat_dvd_iff_le (D_B_pos n).ne').mp hdvd

lemma phi_dvd_of_val {n : ℕ} {e : ℕ → ℕ}
    (_he : ∀ p, 0 < e p → 91 * n < p ^ 2 ∧ p ≤ 33 * n ∧ ∀ y : ℝ, (e p : ℤ) ≤ phi0 ((n : ℝ) / p) y)
    {q : ℚ} (hint : ∃ z : ℤ, q = z)
    (hval : ∀ p, p.Prime → 0 < e p → q = 0 ∨ (e p : ℤ) ≤ padicValRat p q) :
    ∃ z : ℤ, q / ((∏ p ∈ (Icc 1 (33 * n)).filter Nat.Prime, p ^ e p : ℕ) : ℚ) = z := by
  obtain ⟨z, rfl⟩ := hint
  set Φ := ∏ p ∈ (Icc 1 (33 * n)).filter Nat.Prime, p ^ e p
  have hΦpos : 0 < Φ := Finset.prod_pos fun p hp ↦ pow_pos (mem_filter.mp hp).2.pos _
  have hdvd : (Φ : ℤ) ∣ z := by
    dsimp [Φ]; push_cast
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · refine Finset.prod_dvd_of_coprime ?_ fun p hp ↦ ?_
      · intro p₁ h₁ p₂ h₂ hne
        have hc : Nat.Coprime (p₁ ^ e p₁) (p₂ ^ e p₂) :=
          ((Nat.coprime_primes (mem_filter.mp h₁).2 (mem_filter.mp h₂).2).mpr hne).pow _ _
        simpa using hc.isCoprime
      · by_cases he0 : e p = 0
        · simp [he0]
        · have hp_pr : p.Prime := (mem_filter.mp hp).2
          have : Fact p.Prime := ⟨hp_pr⟩
          have hq0 : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz0
          have hv := (hval p hp_pr (Nat.pos_of_ne_zero he0)).resolve_left hq0
          rw [padicValRat.of_int] at hv
          have hv' : e p ≤ padicValNat p z.natAbs := by exact_mod_cast hv
          have hd : p ^ e p ∣ z.natAbs := (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hz0)).mpr hv'
          exact Int.dvd_natAbs.mp (by exact_mod_cast hd)
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k, ?_⟩
  have hΦq : (Φ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hΦpos.ne'
  rw [hk]; push_cast; field_simp [hΦq]

/- ### Part 5: Real linear form `F_n` and `D_B(n) / Φ(n)` integrality -/

noncomputable def Rdd_n (n : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Icc (2 * n) (35 * n), ∑ i ∈ Icc (1 : ℕ) 10,
    ((i * (i + 1) : ℕ) : ℝ) * (cCoeff n i m : ℝ) / (t + (m : ℝ)) ^ (i + 2)

noncomputable def F_n (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑' k : ℕ, Rdd_n n ((k : ℝ) + 1)

noncomputable def aCoef (n i : ℕ) : ℚ :=
  ((i * (i + 1) / 2 : ℕ) : ℚ) * ∑ m ∈ Icc (2 * n) (35 * n), cCoeff n i m

noncomputable def aZero (n : ℕ) : ℚ :=
  ∑ i ∈ Icc (1 : ℕ) 10, ((i * (i + 1) / 2 : ℕ) : ℚ) *
    ∑ m ∈ Icc (2 * n) (35 * n), cCoeff n i m * ∑ j ∈ Icc 1 m, (1 : ℚ) / (j : ℚ) ^ (i + 2)

lemma zeta_real_eq_tsum {j : ℕ} (hj : 2 ≤ j) :
    riemannZeta (j : ℂ) = ((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ j : ℝ) : ℂ) := by
  have hre : 1 < ((j : ℂ)).re := by simp; exact_mod_cast (by omega : 1 < j)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [Complex.cpow_natCast]; push_cast; rfl

lemma hasSum_shifted_inv_pow {j : ℕ} (hj : 2 ≤ j) (m : ℕ) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) + (m : ℝ)) ^ j)
      ((riemannZeta (j : ℂ)).re - ∑ r ∈ Icc 1 m, (1 : ℝ) / (r : ℝ) ^ j) := by
  have hsum : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ j) := by
    have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ j)⁻¹) := by
      simpa using (Real.summable_nat_pow_inv (p := j)).mpr (by omega)
    simpa [one_div] using (summable_nat_add_iff 1).mpr h1
  have hshift := (summable_nat_add_iff m).mpr hsum
  have heq : (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) + (m : ℝ)) ^ j) =
      fun k : ℕ ↦ (1 : ℝ) / ((((k + m : ℕ) : ℝ) + 1) ^ j) := by ext k; push_cast; ring_nf
  have htsum : ∑' k : ℕ, (1 : ℝ) / ((((k + m : ℕ) : ℝ) + 1) ^ j) =
      (riemannZeta (j : ℂ)).re - ∑ r ∈ Icc 1 m, (1 : ℝ) / (r : ℝ) ^ j := by
    have hsplit := hsum.sum_add_tsum_nat_add m
    have hfin : ∑ k ∈ range m, (1 : ℝ) / ((k : ℝ) + 1) ^ j = ∑ r ∈ Icc 1 m, (1 : ℝ) / (r : ℝ) ^ j :=
      Finset.sum_nbij' (· + 1) (· - 1)
        (fun k hk ↦ mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (mem_range.mp hk)⟩)
        (fun r hr ↦ mem_range.mpr (by have := mem_Icc.mp hr; omega))
        (fun k _ ↦ by omega)
        (fun r hr ↦ by have := mem_Icc.mp hr; omega)
        (fun k _ ↦ by push_cast; rfl)
    have hzr : (riemannZeta (j : ℂ)).re = ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ j := by
      rw [zeta_real_eq_tsum hj, Complex.ofReal_re]
    linarith
  rw [heq, ← htsum]; exact hshift.hasSum

lemma half_mul_consecutive (i : ℕ) : (1 / 2 : ℝ) * ((i * (i + 1) : ℕ) : ℝ) = ((i * (i + 1) / 2 : ℕ) : ℝ) := by
  have hdvd : 2 ∣ i * (i + 1) := Nat.even_mul_succ_self i |>.two_dvd
  have h2 : (2 : ℝ) * ((i * (i + 1) / 2 : ℕ) : ℝ) = ((i * (i + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  linarith

lemma F_n_eq_linear_form {n : ℕ} (hn : 1 ≤ n) :
    F_n n = (aCoef n 3 : ℝ) * (riemannZeta 5).re + (aCoef n 5 : ℝ) * (riemannZeta 7).re +
      (aCoef n 7 : ℝ) * (riemannZeta 9).re + (aCoef n 9 : ℝ) * (riemannZeta 11).re - (aZero n : ℝ) := by
  have htot : HasSum (fun k : ℕ ↦ Rdd_n n ((k : ℝ) + 1))
      (∑ m ∈ Icc (2 * n) (35 * n), ∑ i ∈ Icc (1 : ℕ) 10,
        ((i * (i + 1) : ℕ) : ℝ) * (cCoeff n i m : ℝ) *
          ((riemannZeta ((i + 2 : ℕ) : ℂ)).re - ∑ j ∈ Icc 1 m, (1 : ℝ) / (j : ℝ) ^ (i + 2))) := by
    unfold Rdd_n
    refine hasSum_sum fun m _ ↦ hasSum_sum fun i hi ↦ ?_
    exact ((hasSum_shifted_inv_pow (by have := (mem_Icc.mp hi).1; omega) m).mul_left _).congr_fun fun k ↦ by ring
  unfold F_n
  rw [htot.tsum_eq, Finset.sum_comm, Finset.mul_sum]
  have hsplit : ∑ i ∈ Icc (1 : ℕ) 10, (1 / 2 : ℝ) * ∑ m ∈ Icc (2 * n) (35 * n),
      ((i * (i + 1) : ℕ) : ℝ) * (cCoeff n i m : ℝ) *
        ((riemannZeta ((i + 2 : ℕ) : ℂ)).re - ∑ j ∈ Icc 1 m, (1 : ℝ) / (j : ℝ) ^ (i + 2)) =
      (∑ i ∈ Icc (1 : ℕ) 10, (aCoef n i : ℝ) * (riemannZeta ((i + 2 : ℕ) : ℂ)).re) - (aZero n : ℝ) := by
    unfold aCoef aZero
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← half_mul_consecutive i]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [mul_sub]; congr 1
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ by push_cast; ring
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by push_cast; ring
  rw [hsplit]; congr 1
  have h1 : aCoef n 1 = 0 := by unfold aCoef; rw [sum_cCoeff_one hn, mul_zero]
  have hev : ∀ i, Even i → aCoef n i = 0 := fun i hi ↦ by unfold aCoef; rw [sum_cCoeff_even hi, mul_zero]
  rw [show Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
  simp [h1, hev 2 (by decide), hev 4 (by decide), hev 6 (by decide), hev 8 (by decide), hev 10 (by decide)]
  ring_nf

theorem linear_form_int {n : ℕ} (hn : 1 ≤ n) {e : ℕ → ℕ}
    (he : ∀ p, 0 < e p → 91 * n < p ^ 2 ∧ p ≤ 33 * n ∧ ∀ y : ℝ, (e p : ℤ) ≤ phi0 ((n : ℝ) / p) y) :
    ∃ A0 A5 A7 A9 A11 : ℤ,
      ((D_B n : ℝ) / ((∏ p ∈ (Icc 1 (33 * n)).filter Nat.Prime, p ^ e p : ℕ) : ℝ)) * F_n n =
        A5 * (riemannZeta 5).re + A7 * (riemannZeta 7).re + A9 * (riemannZeta 9).re + A11 * (riemannZeta 11).re - A0 := by
  set Φ := ∏ p ∈ (Icc 1 (33 * n)).filter Nat.Prime, p ^ e p
  have hterm_val : ∀ p, p.Prime → 0 < e p → ∀ i ∈ Icc (1 : ℕ) 10, ∀ m ∈ Icc (2 * n) (35 * n),
      (D_B n : ℚ) * cCoeff n i m = 0 ∨ (e p : ℤ) + (i : ℤ) + 2 ≤ padicValRat p ((D_B n : ℚ) * cCoeff n i m) := by
    intro p hp hep i hi m hm
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨hp2, hp33, hphi⟩ := he p hep
    by_cases h0 : cCoeff n i m = 0
    · exact Or.inl (by simp [h0])
    · right
      have hDBne : (D_B n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (D_B_pos n).ne'
      rw [padicValRat.mul hDBne h0, padicValRat.of_nat]
      have hDBv : (12 : ℤ) ≤ (padicValNat p (D_B n) : ℤ) := by exact_mod_cast padicValInt_D_B_ge hp33
      have himu : 1 ≤ i ∧ i ≤ mu n m := by
        by_contra h; exact h0 (by unfold cCoeff; exact if_neg h)
      have hfv := (fPS_valGe hn (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 hp2 (mu n m - i)).resolve_left (by
        simpa [cCoeff, himu] using h0)
      have hcval : (e p : ℤ) - (10 - (i : ℤ)) ≤ padicValRat p (cCoeff n i m) := by
        have hpe := hphi (((m + 27 * n : ℕ) : ℝ) / p)
        have : cCoeff n i m = PowerSeries.coeff (mu n m - i) (fPS n m) := by unfold cCoeff; exact if_pos himu
        rw [this]; omega
      omega
  have haCoef_div : ∀ i ∈ Icc (1 : ℕ) 10, ∃ z : ℤ, ((D_B n : ℚ) * aCoef n i) / (Φ : ℚ) = z := by
    intro i hi
    refine phi_dvd_of_val he ?_ ?_
    · unfold aCoef
      rw [mul_left_comm, Finset.mul_sum]
      have hterm : ∀ m ∈ Icc (2 * n) (35 * n), ∃ z : ℤ, (D_B n : ℚ) * cCoeff n i m = z := fun m hm ↦
        D_B_mul_cCoeff_int (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
      choose z hz using hterm
      refine ⟨((i * (i + 1) / 2 : ℕ) : ℤ) * ∑ m ∈ (Icc (2 * n) (35 * n)).attach, z m.1 m.2, ?_⟩
      push_cast; rw [← Finset.sum_attach (Icc (2 * n) (35 * n))]
      congr 1; exact Finset.sum_congr rfl fun m _ ↦ hz m.1 m.2
    · intro p hp hep
      have : Fact p.Prime := ⟨hp⟩
      unfold aCoef
      rw [mul_left_comm, Finset.mul_sum]
      have hsum_val : (∑ m ∈ Icc (2 * n) (35 * n), (D_B n : ℚ) * cCoeff n i m) = 0 ∨
          (e p : ℤ) ≤ padicValRat p (∑ m ∈ Icc (2 * n) (35 * n), (D_B n : ℚ) * cCoeff n i m) := by
        have hle : ∀ m ∈ Icc (2 * n) (35 * n), (D_B n : ℚ) * cCoeff n i m = 0 ∨
            (e p : ℤ) ≤ padicValRat p ((D_B n : ℚ) * cCoeff n i m) := fun m hm ↦
          (hterm_val p hp hep i hi m hm).imp id fun h ↦ by omega
        clear hterm_val
        generalize (Icc (2 * n) (35 * n)) = S at hle ⊢
        induction S using Finset.induction_on with
        | empty => exact Or.inl (by simp)
        | insert a s ha ih =>
          rw [sum_insert ha]
          by_cases h0 : (D_B n : ℚ) * cCoeff n i a + ∑ x ∈ s, (D_B n : ℚ) * cCoeff n i x = 0
          · exact Or.inl h0
          · right
            rcases hle a (mem_insert_self a s) with h1 | h1
            · rw [h1, zero_add] at h0 ⊢; exact (ih fun m hm ↦ hle m (mem_insert_of_mem hm)).resolve_left h0
            · rcases ih (fun m hm ↦ hle m (mem_insert_of_mem hm)) with h2 | h2
              · rw [h2, add_zero] at h0 ⊢; exact h1
              · exact (le_min h1 h2).trans (padicValRat.min_le_padicValRat_add h0)
      rcases hsum_val with h0 | hval
      · exact Or.inl (by simp [h0])
      · by_cases hmul0 : ((i * (i + 1) / 2 : ℕ) : ℚ) * ∑ m ∈ Icc (2 * n) (35 * n), (D_B n : ℚ) * cCoeff n i m = 0
        · exact Or.inl hmul0
        · right
          rw [padicValRat.mul (left_ne_zero_of_mul hmul0) (right_ne_zero_of_mul hmul0), padicValRat.of_nat]
          omega
  have haZero_div : ∃ z : ℤ, ((D_B n : ℚ) * aZero n) / (Φ : ℚ) = z := by
    refine phi_dvd_of_val he ?_ ?_
    · unfold aZero
      rw [Finset.mul_sum]
      have hterm : ∀ i ∈ Icc (1 : ℕ) 10, ∀ m ∈ Icc (2 * n) (35 * n), ∀ j ∈ Icc 1 m,
          ∃ z : ℤ, (D_B n : ℚ) * (cCoeff n i m / (j : ℚ) ^ (i + 2)) = z := fun i hi m hm j hj ↦
        D_B_mul_cCoeff_div_j_int (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
      choose z hz using hterm
      refine ⟨∑ i ∈ (Icc (1 : ℕ) 10).attach, ((i.1 * (i.1 + 1) / 2 : ℕ) : ℤ) *
        ∑ m ∈ (Icc (2 * n) (35 * n)).attach, ∑ j ∈ (Icc 1 m.1).attach, z i.1 i.2 m.1 m.2 j.1 j.2, ?_⟩
      push_cast
      rw [← Finset.sum_attach (Icc (1 : ℕ) 10) (fun i ↦ (D_B n : ℚ) * (((i * (i + 1) / 2 : ℕ) : ℚ) *
        ∑ m ∈ Icc (2 * n) (35 * n), cCoeff n i m * ∑ j ∈ Icc 1 m, (1 : ℚ) / (j : ℚ) ^ (i + 2)))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      rw [← Finset.sum_attach (Icc (2 * n) (35 * n)) (fun m ↦ (D_B n : ℚ) * (cCoeff n i.1 m * ∑ j ∈ Icc 1 m, (1 : ℚ) / (j : ℚ) ^ (i.1 + 2)))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_attach (Icc 1 m.1) (fun j ↦ (D_B n : ℚ) * (cCoeff n i.1 m.1 * ((1 : ℚ) / (j : ℚ) ^ (i.1 + 2))))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hz i.1 i.2 m.1 m.2 j.1 j.2]; ring
    · intro p hp hep
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨hp2, hp33, _⟩ := he p hep
      have hsum_val_aux : ∀ {ι : Type} (s : Finset ι) (g : ι → ℚ),
          (∀ x ∈ s, g x = 0 ∨ (e p : ℤ) ≤ padicValRat p (g x)) →
          (∑ x ∈ s, g x) = 0 ∨ (e p : ℤ) ≤ padicValRat p (∑ x ∈ s, g x) := by
        intro ι s g hg
        classical
        induction s using Finset.induction_on with
        | empty => exact Or.inl (by simp)
        | insert a s ha ih =>
          rw [sum_insert ha]
          by_cases h0 : g a + ∑ x ∈ s, g x = 0
          · exact Or.inl h0
          · right
            rcases hg a (mem_insert_self a s) with h1 | h1
            · rw [h1, zero_add] at h0 ⊢; exact (ih fun x hx ↦ hg x (mem_insert_of_mem hx)).resolve_left h0
            · rcases ih (fun x hx ↦ hg x (mem_insert_of_mem hx)) with h2 | h2
              · rw [h2, add_zero] at h0 ⊢; exact h1
              · exact (le_min h1 h2).trans (padicValRat.min_le_padicValRat_add h0)
      unfold aZero; rw [Finset.mul_sum]
      refine hsum_val_aux (Icc (1 : ℕ) 10) _ fun i hi ↦ ?_
      rw [mul_left_comm, Finset.mul_sum]
      have hinner : (∑ m ∈ Icc (2 * n) (35 * n), (D_B n : ℚ) * (cCoeff n i m * ∑ j ∈ Icc 1 m, (1 : ℚ) / (j : ℚ) ^ (i + 2))) = 0 ∨
          (e p : ℤ) ≤ padicValRat p (∑ m ∈ Icc (2 * n) (35 * n), (D_B n : ℚ) * (cCoeff n i m * ∑ j ∈ Icc 1 m, (1 : ℚ) / (j : ℚ) ^ (i + 2))) := by
        refine hsum_val_aux (Icc (2 * n) (35 * n)) _ fun m hm ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine hsum_val_aux (Icc 1 m) _ fun j hj ↦ ?_
        have hterm_eq : (D_B n : ℚ) * (cCoeff n i m * ((1 : ℚ) / (j : ℚ) ^ (i + 2))) =
            ((D_B n : ℚ) * cCoeff n i m) / (j : ℚ) ^ (i + 2) := by ring
        rw [hterm_eq]
        rcases hterm_val p hp hep i hi m hm with h0 | hv
        · exact Or.inl (by simp [h0])
        · by_cases hnum0 : (D_B n : ℚ) * cCoeff n i m = 0
          · exact Or.inl (by simp [hnum0])
          · right
            have hj1 := (mem_Icc.mp hj).1; have hjm := (mem_Icc.mp hj).2; have hm35 := (mem_Icc.mp hm).2
            have hjq : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [padicValRat.div hnum0 (pow_ne_zero _ hjq), padicValRat.pow (j : ℚ), padicValRat.of_nat,
              padicValNat_of_lt_sq (by omega) (by omega : j < p ^ 2)]
            split_ifs <;> push_cast <;> omega
      rcases hinner with h0 | hv
      · exact Or.inl (by rw [h0, mul_zero])
      · by_cases h0 : ((i * (i + 1) / 2 : ℕ) : ℚ) * ∑ m ∈ Icc (2 * n) (35 * n), (D_B n : ℚ) * (cCoeff n i m * ∑ j ∈ Icc 1 m, (1 : ℚ) / (j : ℚ) ^ (i + 2)) = 0
        · exact Or.inl h0
        · right; rw [padicValRat.mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), padicValRat.of_nat]; omega
  obtain ⟨A0, hA0⟩ := haZero_div
  obtain ⟨A5, hA5⟩ := haCoef_div 3 (by decide)
  obtain ⟨A7, hA7⟩ := haCoef_div 5 (by decide)
  obtain ⟨A9, hA9⟩ := haCoef_div 7 (by decide)
  obtain ⟨A11, hA11⟩ := haCoef_div 9 (by decide)
  refine ⟨A0, A5, A7, A9, A11, ?_⟩
  rw [F_n_eq_linear_form hn]
  have hcast : ∀ (q : ℚ) (z : ℤ), ((D_B n : ℚ) * q) / (Φ : ℚ) = z → ((D_B n : ℝ) / (Φ : ℝ)) * (q : ℝ) = (z : ℝ) := fun q z h ↦ by
    have hr := congrArg (Rat.cast (K := ℝ)) h
    rw [div_mul_eq_mul_div]; simpa using hr
  have hc0 := hcast _ _ hA0; have hc5 := hcast _ _ hA5; have hc7 := hcast _ _ hA7
  have hc9 := hcast _ _ hA9; have hc11 := hcast _ _ hA11
  calc ((D_B n : ℝ) / (Φ : ℝ)) * ((aCoef n 3 : ℝ) * (riemannZeta 5).re + (aCoef n 5 : ℝ) * (riemannZeta 7).re +
        (aCoef n 7 : ℝ) * (riemannZeta 9).re + (aCoef n 9 : ℝ) * (riemannZeta 11).re - (aZero n : ℝ))
      = (((D_B n : ℝ) / (Φ : ℝ)) * (aCoef n 3 : ℝ)) * (riemannZeta 5).re +
        (((D_B n : ℝ) / (Φ : ℝ)) * (aCoef n 5 : ℝ)) * (riemannZeta 7).re +
        (((D_B n : ℝ) / (Φ : ℝ)) * (aCoef n 7 : ℝ)) * (riemannZeta 9).re +
        (((D_B n : ℝ) / (Φ : ℝ)) * (aCoef n 9 : ℝ)) * (riemannZeta 11).re -
        ((D_B n : ℝ) / (Φ : ℝ)) * (aZero n : ℝ) := by ring
    _ = _ := by rw [hc0, hc5, hc7, hc9, hc11]

/- ### Part 6: Complex `R_n`, Gamma form `G_n`, vanishing of `Rdd_n` at `1..27n`, and contour integral -/

noncomputable def R_n (n : ℕ) (z : ℂ) : ℂ :=
  (C_n n : ℂ) * (((37 * n : ℕ) : ℂ) + 2 * z) *
    (∏ m ∈ Icc 1 (27 * n), (z - (m : ℂ))) ^ 3 *
    (∏ m ∈ Icc (37 * n + 1) (64 * n), (z + (m : ℂ))) ^ 3 /
    (∏ u ∈ Icc (1 : ℕ) 10, ∏ r ∈ Icc ((1 + u) * n) ((36 - u) * n), (z + (r : ℂ)))

noncomputable def G_n (n : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ n * Complex.cos ((π : ℂ) * z) * (C_n n : ℂ) * (((37 * n : ℕ) : ℂ) + 2 * z) *
    (Complex.Gamma z ^ 3 * Complex.Gamma (((27 * n + 1 : ℕ) : ℂ) - z) ^ 3 *
      (Complex.Gamma (z + ((64 * n + 1 : ℕ) : ℂ)) / Complex.Gamma (z + ((37 * n + 1 : ℕ) : ℂ))) ^ 3) *
    ∏ u ∈ Icc (1 : ℕ) 10, (Complex.Gamma (z + (((1 + u) * n : ℕ) : ℂ)) / Complex.Gamma (z + (((36 - u) * n + 1 : ℕ) : ℂ)))

lemma R_n_partial_fraction {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ∀ m ∈ Icc (2 * n) (35 * n), z + (m : ℂ) ≠ 0) :
    R_n n z = ∑ m ∈ Icc (2 * n) (35 * n), ∑ i ∈ Icc (1 : ℕ) 10, (cCoeff n i m : ℂ) * (z + (m : ℂ))⁻¹ ^ i := by
  have hQne : Polynomial.aeval z (Q_n n) ≠ 0 := by
    rw [Q_n_eq_prod_pow hn, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun m hm ↦ by
      simp only [map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_natCast]
      exact pow_ne_zero _ (hz m hm)
  have hP : Polynomial.aeval z (P_n n) = (C_n n : ℂ) * (((37 * n : ℕ) : ℂ) + 2 * z) *
      (∏ m ∈ Icc 1 (27 * n), (z - (m : ℂ))) ^ 3 * (∏ m ∈ Icc (37 * n + 1) (64 * n), (z + (m : ℂ))) ^ 3 := by
    unfold P_n; simp [map_mul, map_pow, map_add, map_sub, map_prod]
  have hQ : Polynomial.aeval z (Q_n n) = ∏ u ∈ Icc (1 : ℕ) 10, ∏ r ∈ Icc ((1 + u) * n) ((36 - u) * n), (z + (r : ℂ)) := by
    unfold Q_n; simp [map_prod, map_add]
  unfold R_n
  rw [← hP, ← hQ, div_eq_iff hQne]
  have hpf := congrArg (Polynomial.aeval z) (partial_fraction_poly hn)
  rw [hpf, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [map_sum, Finset.sum_mul]
  have hsplit : ∑ i ∈ Icc (1 : ℕ) 10, (cCoeff n i m : ℂ) * (z + (m : ℂ))⁻¹ ^ i * Polynomial.aeval z (Q_n n) =
      ∑ i ∈ Icc 1 (mu n m), (cCoeff n i m : ℂ) * (z + (m : ℂ))⁻¹ ^ i * Polynomial.aeval z (Q_n n) := by
    symm
    refine Finset.sum_subset (Icc_subset_Icc_right (mu_le_ten n m)) fun i hi hnot ↦ ?_
    have h0 : cCoeff n i m = 0 := by unfold cCoeff; rw [if_neg]; intro h; exact hnot (mem_Icc.mpr h)
    simp [h0]
  rw [hsplit]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have himu := (mem_Icc.mp hi).2
  have hQwo := congrArg (Polynomial.aeval z) (Q_n_eq_pow_mul_Q_wo n m)
  simp only [map_mul, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_natCast] at hQwo ⊢
  rw [hQwo]
  have hzm := hz m hm
  have hpow : (z + (m : ℂ))⁻¹ ^ i * (z + (m : ℂ)) ^ (mu n m) = (z + (m : ℂ)) ^ (mu n m - i) := by
    rw [inv_pow]
    conv_lhs => rw [← Nat.sub_add_cancel himu, pow_add]
    field_simp [pow_ne_zero i hzm]
  linear_combination (cCoeff n i m : ℂ) * Polynomial.aeval z (Q_wo n m) * hpow.symm

lemma Rdd_n_zero_of_le {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk27 : k ≤ 27 * n) : Rdd_n n (k : ℝ) = 0 := by
  let f (t : ℝ) : ℝ := Polynomial.aeval t (P_n n) / Polynomial.aeval t (Q_n n)
  let g (t : ℝ) : ℝ := ∑ m ∈ Icc (2 * n) (35 * n), ∑ i ∈ Icc (1 : ℕ) 10, (cCoeff n i m : ℝ) / (t + (m : ℝ)) ^ i
  let g1 (t : ℝ) : ℝ := ∑ m ∈ Icc (2 * n) (35 * n), ∑ i ∈ Icc (1 : ℕ) 10, -((i : ℝ) * (cCoeff n i m : ℝ)) / (t + (m : ℝ)) ^ (i + 1)
  have hQpos : ∀ t : ℝ, 0 < t → Polynomial.aeval t (Q_n n) ≠ 0 := fun t ht ↦ by
    rw [Q_n_eq_prod_pow hn, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ by
      simp only [map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_natCast]
      exact pow_ne_zero _ (by positivity)
  have hfg : ∀ t : ℝ, 0 < t → f t = g t := fun t ht ↦ by
    have hR := R_n_partial_fraction hn (z := (t : ℂ)) fun m _ h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hP : (Polynomial.aeval t (P_n n) : ℂ) = Polynomial.aeval (t : ℂ) (P_n n) := by
      unfold P_n; simp [map_mul, map_pow, map_add, map_sub, map_prod]
    have hQ : (Polynomial.aeval t (Q_n n) : ℂ) = Polynomial.aeval (t : ℂ) (Q_n n) := by
      unfold Q_n; simp [map_prod, map_add]
    have hC : ((f t : ℝ) : ℂ) = ((g t : ℝ) : ℂ) := by
      dsimp [f, g]; push_cast; rw [hP, hQ]
      have hRe : Polynomial.aeval (t : ℂ) (P_n n) / Polynomial.aeval (t : ℂ) (Q_n n) = R_n n (t : ℂ) := by
        unfold P_n Q_n R_n; simp [map_mul, map_pow, map_add, map_sub, map_prod]
      rw [hRe, hR]; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inv_pow, div_eq_mul_inv]
    exact Complex.ofReal_injective hC
  have hdg : ∀ t : ℝ, 0 < t → HasDerivAt g (g1 t) t := fun t ht ↦ by
    refine HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hne : t + (m : ℝ) ≠ 0 := by positivity
    have hlin : HasDerivAt (fun x : ℝ ↦ x + (m : ℝ)) 1 t := by simpa using (hasDerivAt_id t).add_const (m : ℝ)
    refine ((hlin.pow i).inv (pow_ne_zero i hne) |>.const_mul (cCoeff n i m : ℝ) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [div_eq_mul_inv])).congr_deriv ?_
    dsimp only [Pi.pow_apply]; rw [mul_one, ← pow_mul]; field_simp [hne]
    rw [show i * 2 = (i - 1) + (i + 1) by omega, pow_add]; ring
  have hdg1 : ∀ t : ℝ, 0 < t → HasDerivAt g1 (Rdd_n n t) t := fun t ht ↦ by
    refine HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun i hi ↦ ?_
    have hne : t + (m : ℝ) ≠ 0 := by positivity
    have hlin : HasDerivAt (fun x : ℝ ↦ x + (m : ℝ)) 1 t := by simpa using (hasDerivAt_id t).add_const (m : ℝ)
    refine ((hlin.pow (i + 1)).inv (pow_ne_zero (i + 1) hne) |>.const_mul (-((i : ℝ) * (cCoeff n i m : ℝ))) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [div_eq_mul_inv])).congr_deriv ?_
    dsimp only [Pi.pow_apply]; push_cast; rw [mul_one, ← pow_mul]; field_simp [hne]
    rw [show (i + 1) * 2 = i + (i + 2) by omega, pow_add]; ring
  have hk_mem : k ∈ Icc 1 (27 * n) := mem_Icc.mpr ⟨hk1, hk27⟩
  let num (t : ℝ) : ℝ := (C_n n : ℝ) * (((37 * n : ℕ) : ℝ) + 2 * t) *
    (∏ m ∈ (Icc 1 (27 * n)).erase k, (t - (m : ℝ))) ^ 3 *
    (∏ m ∈ Icc (37 * n + 1) (64 * n), (t + (m : ℝ))) ^ 3
  let den (t : ℝ) : ℝ := ∏ u ∈ Icc (1 : ℕ) 10, ∏ r ∈ Icc ((1 + u) * n) ((36 - u) * n), (t + (r : ℝ))
  let h (t : ℝ) : ℝ := num t / den t
  have hden_eq (t : ℝ) : den t = Polynomial.aeval t (Q_n n) := by
    unfold Q_n; simp [den, map_prod, map_add]
  have hden_pos : ∀ t : ℝ, 0 < t → den t ≠ 0 := fun t ht ↦ by rw [hden_eq]; exact hQpos t ht
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hh_diff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ h t := fun t ht ↦ by
    have h1 : DifferentiableAt ℝ num t := by dsimp [num]; fun_prop
    have h2 : DifferentiableAt ℝ den t := by dsimp [den]; fun_prop
    exact h1.div h2 (hden_pos t ht)
  have hf_eq (t : ℝ) : f t = (t - (k : ℝ)) ^ 3 * h t := by
    dsimp [f, h]
    rw [← hden_eq]
    have hP_eval : Polynomial.aeval t (P_n n) = (t - (k : ℝ)) ^ 3 * num t := by
      unfold P_n
      simp only [num, map_mul, map_pow, map_add, map_sub, map_prod, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_natCast, Rat.cast_ofNat]
      rw [← Finset.mul_prod_erase _ _ hk_mem, mul_pow]; ring
    rw [hP_eval, mul_div_assoc]
  have hg1_eq : ∀ t : ℝ, 0 < t → g1 t = (t - (k : ℝ)) ^ 2 * (3 * h t + (t - (k : ℝ)) * deriv h t) := fun t ht ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - (k : ℝ)) ^ 3) (3 * (t - (k : ℝ)) ^ 2) t :=
      (((hasDerivAt_id t).sub_const (k : ℝ)).pow 3).congr_deriv (by norm_num)
    have hprod : HasDerivAt g (3 * (t - (k : ℝ)) ^ 2 * h t + (t - (k : ℝ)) ^ 3 * deriv h t) t :=
      (h1.mul (hh_diff t ht).hasDerivAt).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds ht] with x hx; dsimp only [Pi.mul_apply]; rw [← hfg x hx, hf_eq x])
    have heq := (hdg t ht).unique hprod
    rw [heq]; ring
  have hh_cont : ContinuousAt h (k : ℝ) := (hh_diff (k : ℝ) hk_pos).continuousAt
  have hdh_cont : ContinuousAt (deriv h) (k : ℝ) := by
    have hnum_c2 : ContDiffAt ℝ 2 num (k : ℝ) := by dsimp [num]; fun_prop
    have hden_c2 : ContDiffAt ℝ 2 den (k : ℝ) := by dsimp [den]; fun_prop
    have hh_c2 : ContDiffAt ℝ 2 h (k : ℝ) := hnum_c2.div hden_c2 (hden_pos (k : ℝ) hk_pos)
    exact ((hh_c2.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (t - (k : ℝ)) ^ 2 * (3 * h t + (t - (k : ℝ)) * deriv h t)) 0 (k : ℝ) := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun t : ℝ ↦ t⁻¹ • (((k : ℝ) + t - (k : ℝ)) ^ 2 * (3 * h ((k : ℝ) + t) + ((k : ℝ) + t - (k : ℝ)) * deriv h ((k : ℝ) + t)) -
        ((k : ℝ) - (k : ℝ)) ^ 2 * (3 * h (k : ℝ) + ((k : ℝ) - (k : ℝ)) * deriv h (k : ℝ)))) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ t * (3 * h ((k : ℝ) + t) + t * deriv h ((k : ℝ) + t)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [smul_eq_mul, add_sub_cancel_left, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero]
      field_simp [ht]
    rw [tendsto_congr' hslope]
    have hadd0 : Tendsto (fun t : ℝ ↦ (k : ℝ) + t) (𝓝[≠] 0) (𝓝 (k : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (k : ℝ)) (f := 𝓝[≠] (0 : ℝ))).add
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    have ht1 : Tendsto (fun t : ℝ ↦ h ((k : ℝ) + t)) (𝓝[≠] 0) (𝓝 (h (k : ℝ))) := hh_cont.tendsto.comp hadd0
    have ht2 : Tendsto (fun t : ℝ ↦ deriv h ((k : ℝ) + t)) (𝓝[≠] 0) (𝓝 (deriv h (k : ℝ))) := hdh_cont.tendsto.comp hadd0
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht0.mul ((tendsto_const_nhds.mul ht1).add (ht0.mul ht2))
  exact (hdg1 (k : ℝ) hk_pos).unique (hd2.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hk_pos] with t ht; exact hg1_eq t ht))

lemma Gamma_sub_eq_prod {z : ℂ} (hz : ∀ k : ℕ, z ≠ (k : ℂ)) (N : ℕ) :
    Complex.Gamma (((N + 1 : ℕ) : ℂ) - z) =
      (-1 : ℂ) ^ N * (∏ m ∈ Icc 1 N, (z - (m : ℂ))) * Complex.Gamma (1 - z) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have harg : (((N + 1 + 1 : ℕ) : ℂ) - z) = (((N + 1 : ℕ) : ℂ) - z) + 1 := by push_cast; ring
    have hne : (((N + 1 : ℕ) : ℂ) - z) ≠ 0 := fun h ↦ hz (N + 1) (sub_eq_zero.mp h).symm
    rw [harg, Complex.Gamma_add_one _ hne, ih, prod_Icc_succ_top (by omega : 1 ≤ N + 1), pow_succ]
    push_cast; ring

lemma prod_mul_Gamma_eq {z : ℂ} (hz : 0 < z.re) (a b : ℕ) (hab : a ≤ b) :
    (∏ m ∈ Icc a b, (z + (m : ℂ))) * Complex.Gamma (z + (a : ℂ)) = Complex.Gamma (z + ((b + 1 : ℕ) : ℂ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Icc_self, prod_singleton]
    have hne : z + (a : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    rw [show z + ((a + 1 : ℕ) : ℂ) = (z + (a : ℂ)) + 1 by push_cast; ring, Complex.Gamma_add_one _ hne]
  | succ k hle ih =>
    rw [prod_Icc_succ_top (by omega : a ≤ k + 1), mul_right_comm, ih]
    have hne : z + ((k + 1 : ℕ) : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    rw [show z + ((k + 1 + 1 : ℕ) : ℂ) = (z + ((k + 1 : ℕ) : ℂ)) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ hne, mul_comm]

lemma R_n_mul_cot_eq_G_n {n : ℕ} {z : ℂ} (hz_re : 0 < z.re) (hz_not_int : ∀ k : ℤ, z ≠ (k : ℂ)) :
    R_n n z * ((π : ℂ) ^ 3 * Complex.cos ((π : ℂ) * z) / Complex.sin ((π : ℂ) * z) ^ 3) = G_n n z := by
  have hz_nat : ∀ k : ℕ, z ≠ (k : ℂ) := fun k ↦ by simpa using hz_not_int (k : ℤ)
  have hGne (a : ℕ) : Complex.Gamma (z + (a : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hA_refl : (∏ m ∈ Icc 1 (27 * n), (z - (m : ℂ))) * ((π : ℂ) / Complex.sin ((π : ℂ) * z)) =
      (-1 : ℂ) ^ (27 * n) * (Complex.Gamma z * Complex.Gamma (((27 * n + 1 : ℕ) : ℂ) - z)) := by
    rw [Gamma_sub_eq_prod hz_nat (27 * n), ← Complex.Gamma_mul_Gamma_one_sub z]
    have hs2 : (-1 : ℂ) ^ (27 * n) * (-1 : ℂ) ^ (27 * n) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination -(Complex.Gamma z * Complex.Gamma (1 - z) * ∏ m ∈ Icc 1 (27 * n), (z - (m : ℂ))) * hs2
  have hA3 : (∏ m ∈ Icc 1 (27 * n), (z - (m : ℂ))) ^ 3 * ((π : ℂ) ^ 3 / Complex.sin ((π : ℂ) * z) ^ 3) =
      (-1 : ℂ) ^ n * (Complex.Gamma z ^ 3 * Complex.Gamma (((27 * n + 1 : ℕ) : ℂ) - z) ^ 3) := by
    have hc := congrArg (· ^ 3) hA_refl
    rw [mul_pow, div_pow, mul_pow, mul_pow, ← pow_mul] at hc
    rw [show (-1 : ℂ) ^ (27 * n * 3) = (-1 : ℂ) ^ n by
      rw [show 27 * n * 3 = 2 * (40 * n) + n by omega, pow_add, pow_mul]; norm_num] at hc
    exact hc
  have hB : ∏ m ∈ Icc (37 * n + 1) (64 * n), (z + (m : ℂ)) =
      Complex.Gamma (z + ((64 * n + 1 : ℕ) : ℂ)) / Complex.Gamma (z + ((37 * n + 1 : ℕ) : ℂ)) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · have hne1 : Complex.Gamma (z + 1) ≠ 0 := by simpa using hGne 1
      simp [hne1]
    · rw [eq_div_iff (hGne (37 * n + 1))]; exact prod_mul_Gamma_eq hz_re (37 * n + 1) (64 * n) (by omega)
  have hC : (∏ u ∈ Icc (1 : ℕ) 10, ∏ r ∈ Icc ((1 + u) * n) ((36 - u) * n), (z + (r : ℂ)))⁻¹ =
      ∏ u ∈ Icc (1 : ℕ) 10, (Complex.Gamma (z + (((1 + u) * n : ℕ) : ℂ)) / Complex.Gamma (z + (((36 - u) * n + 1 : ℕ) : ℂ))) := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    have hab : (1 + u) * n ≤ (36 - u) * n := Nat.mul_le_mul_right n (by have := mem_Icc.mp hu; omega)
    have hprod := prod_mul_Gamma_eq hz_re ((1 + u) * n) ((36 - u) * n) hab
    have hne2 := hGne ((36 - u) * n + 1)
    have hprod_ne : (∏ r ∈ Icc ((1 + u) * n) ((36 - u) * n), (z + (r : ℂ))) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hprod; exact hne2 hprod.symm
    rw [eq_div_iff hne2, inv_mul_eq_iff_eq_mul₀ hprod_ne]; exact hprod.symm
  unfold R_n G_n
  rw [div_eq_mul_inv, hC, hB, show (π : ℂ) ^ 3 * Complex.cos ((π : ℂ) * z) / Complex.sin ((π : ℂ) * z) ^ 3 =
    ((π : ℂ) ^ 3 / Complex.sin ((π : ℂ) * z) ^ 3) * Complex.cos ((π : ℂ) * z) by ring]
  linear_combination (C_n n : ℂ) * (((37 * n : ℕ) : ℂ) + 2 * z) *
    (Complex.Gamma (z + ((64 * n + 1 : ℕ) : ℂ)) / Complex.Gamma (z + ((37 * n + 1 : ℕ) : ℂ))) ^ 3 *
    (∏ u ∈ Icc (1 : ℕ) 10, (Complex.Gamma (z + (((1 + u) * n : ℕ) : ℂ)) / Complex.Gamma (z + (((36 - u) * n + 1 : ℕ) : ℂ)))) *
    Complex.cos ((π : ℂ) * z) * hA3

theorem F_n_contour
    (hvert : ∀ (i : ℕ), 1 ≤ i → ∀ (M m : ℕ), 0 < m →
      Integrable (fun y : ℝ ↦ (((M : ℂ) + 1 / 2 + y * I) + m)⁻¹ ^ i * cotK ((M : ℂ) + 1 / 2 + y * I)) ∧
      (∫ y : ℝ, (((M : ℂ) + 1 / 2 + y * I) + m)⁻¹ ^ i * cotK ((M : ℂ) + 1 / 2 + y * I)) =
        -2 * (π : ℂ) * ∑' t : ℕ, ((i * (i + 1) : ℕ) : ℂ) / (((M + t + 1 : ℕ) : ℂ) + m) ^ (i + 2))
    {n M : ℕ} (hn : 1 ≤ n) (hM : M ≤ 27 * n) :
    Integrable (fun y : ℝ ↦ G_n n ((M : ℂ) + 1 / 2 + y * I)) ∧
    ((F_n n : ℝ) : ℂ) = -(1 / (2 * (π : ℂ))) * ∫ y : ℝ, G_n n ((M : ℂ) + 1 / 2 + y * I) := by
  let z (y : ℝ) : ℂ := (M : ℂ) + 1 / 2 + y * I
  have hz_re (y : ℝ) : 0 < (z y).re := by simp [z]; positivity
  have hz_not_int (y : ℝ) (k : ℤ) : z y ≠ (k : ℂ) := fun h ↦ by
    have hre := congrArg Complex.re h; simp [z] at hre
    have h2 : (2 : ℝ) * (M : ℝ) + 1 = (2 : ℝ) * (k : ℝ) := by linarith
    have h2z : (2 : ℤ) * (M : ℤ) + 1 = 2 * k := by exact_mod_cast h2
    omega
  have hG_eq (y : ℝ) : G_n n (z y) = ∑ m ∈ Icc (2 * n) (35 * n), ∑ i ∈ Icc (1 : ℕ) 10,
      ((1 / 2 : ℂ) * (cCoeff n i m : ℂ)) * ((z y + (m : ℂ))⁻¹ ^ i * cotK (z y)) := by
    rw [← R_n_mul_cot_eq_G_n (hz_re y) (hz_not_int y)]
    rw [R_n_partial_fraction hn fun m _ h ↦ by have := congrArg Complex.re h; simp [z] at this; linarith]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold cotK; ring
  have hint_term : ∀ m ∈ Icc (2 * n) (35 * n), ∀ i ∈ Icc (1 : ℕ) 10,
      Integrable (fun y : ℝ ↦ ((1 / 2 : ℂ) * (cCoeff n i m : ℂ)) * ((z y + (m : ℂ))⁻¹ ^ i * cotK (z y))) := fun m hm i hi ↦
    (hvert i (mem_Icc.mp hi).1 M m (by have := (mem_Icc.mp hm).1; omega)).1.const_mul _
  have hint : Integrable (fun y : ℝ ↦ G_n n (z y)) := by
    simp_rw [hG_eq]
    exact integrable_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun i hi ↦ hint_term m hm i hi
  refine ⟨hint, ?_⟩
  have hInt_eq : ∫ y : ℝ, G_n n (z y) = -(π : ℂ) * ∑' t : ℕ, ((Rdd_n n ((M + t + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    simp_rw [hG_eq]
    rw [MeasureTheory.integral_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun i hi ↦ hint_term m hm i hi]
    have hinner : ∀ m ∈ Icc (2 * n) (35 * n),
        (∫ y : ℝ, ∑ i ∈ Icc (1 : ℕ) 10, ((1 / 2 : ℂ) * (cCoeff n i m : ℂ)) * ((z y + (m : ℂ))⁻¹ ^ i * cotK (z y))) =
        -(π : ℂ) * ∑ i ∈ Icc (1 : ℕ) 10, ∑' t : ℕ,
          ((i * (i + 1) : ℕ) : ℂ) * (cCoeff n i m : ℂ) / (((M + t + 1 : ℕ) : ℂ) + (m : ℂ)) ^ (i + 2) := fun m hm ↦ by
      rw [MeasureTheory.integral_finsetSum _ fun i hi ↦ hint_term m hm i hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [MeasureTheory.integral_const_mul, (hvert i (mem_Icc.mp hi).1 M m (by have := (mem_Icc.mp hm).1; omega)).2]
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun t ↦ by ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    congr 1
    have hhasSum : ∀ m ∈ Icc (2 * n) (35 * n), ∀ i ∈ Icc (1 : ℕ) 10,
        Summable (fun t : ℕ ↦ ((i * (i + 1) : ℕ) : ℂ) * (cCoeff n i m : ℂ) / (((M + t + 1 : ℕ) : ℂ) + (m : ℂ)) ^ (i + 2)) := fun m _ i hi ↦ by
      have h1 := (hasSum_shifted_inv_pow (j := i + 2) (by have := (mem_Icc.mp hi).1; omega) (M + m)).summable
      have h2 : Summable (fun t : ℕ ↦ ((1 : ℂ) / (((t : ℂ) + 1) + ((M + m : ℕ) : ℂ)) ^ (i + 2))) :=
        (Complex.summable_ofReal.mpr h1).congr fun t ↦ by push_cast; rfl
      exact (h2.mul_left (((i * (i + 1) : ℕ) : ℂ) * (cCoeff n i m : ℂ))).congr fun t ↦ by push_cast; ring
    have htsum_eq : ∑ m ∈ Icc (2 * n) (35 * n), ∑ i ∈ Icc (1 : ℕ) 10,
        ∑' t : ℕ, ((i * (i + 1) : ℕ) : ℂ) * (cCoeff n i m : ℂ) / (((M + t + 1 : ℕ) : ℂ) + (m : ℂ)) ^ (i + 2) =
        ∑' t : ℕ, ∑ m ∈ Icc (2 * n) (35 * n), ∑ i ∈ Icc (1 : ℕ) 10,
          ((i * (i + 1) : ℕ) : ℂ) * (cCoeff n i m : ℂ) / (((M + t + 1 : ℕ) : ℂ) + (m : ℂ)) ^ (i + 2) := by
      have hs1 : ∀ m ∈ Icc (2 * n) (35 * n),
          (∑ i ∈ Icc (1 : ℕ) 10, ∑' t : ℕ, ((i * (i + 1) : ℕ) : ℂ) * (cCoeff n i m : ℂ) / (((M + t + 1 : ℕ) : ℂ) + (m : ℂ)) ^ (i + 2)) =
          ∑' t : ℕ, ∑ i ∈ Icc (1 : ℕ) 10, ((i * (i + 1) : ℕ) : ℂ) * (cCoeff n i m : ℂ) / (((M + t + 1 : ℕ) : ℂ) + (m : ℂ)) ^ (i + 2) := fun m hm ↦
        (Summable.tsum_finsetSum fun i hi ↦ hhasSum m hm i hi).symm
      rw [Finset.sum_congr rfl hs1]
      exact (Summable.tsum_finsetSum fun m hm ↦ summable_sum fun i hi ↦ hhasSum m hm i hi).symm
    rw [htsum_eq]
    refine tsum_congr fun t ↦ by unfold Rdd_n; push_cast; rfl
  have hshift_F : ∑' t : ℕ, Rdd_n n ((M + t + 1 : ℕ) : ℝ) = ∑' k : ℕ, Rdd_n n ((k : ℝ) + 1) := by
    have hsum : Summable (fun k : ℕ ↦ Rdd_n n ((k : ℝ) + 1)) := by
      unfold Rdd_n
      refine summable_sum fun m _ ↦ summable_sum fun i hi ↦ ?_
      exact ((hasSum_shifted_inv_pow (j := i + 2) (by have := (mem_Icc.mp hi).1; omega) m).summable.mul_left
        (((i * (i + 1) : ℕ) : ℝ) * (cCoeff n i m : ℝ))).congr fun k ↦ by ring
    have hsplit := hsum.sum_add_tsum_nat_add M
    have hzero : ∑ k ∈ range M, Rdd_n n ((k : ℝ) + 1) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl]
        exact Rdd_n_zero_of_le hn (by omega) (by have := mem_range.mp hk; omega)
    rw [hzero, zero_add] at hsplit
    rw [← hsplit]; refine tsum_congr fun t ↦ by congr 1; push_cast; ring
  rw [hInt_eq, ← Complex.ofReal_tsum, hshift_F]
  unfold F_n; push_cast
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

end Sec4

namespace Sec5

open Complex Filter Topology MeasureTheory Finset
open scoped Real

noncomputable def C_n (n : ℕ) : ℚ :=
  (∏ u ∈ Icc (1 : ℕ) 10, (((35 - 2 * u) * n).factorial : ℚ)) / (((27 * n).factorial : ℚ) ^ 6)

noncomputable def G_n (n : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ n * (C_n n : ℂ) * (((37 * n : ℕ) : ℂ) + 2 * z) *
    Complex.Gamma z ^ 3 * Complex.Gamma (((27 * n + 1 : ℕ) : ℂ) - z) ^ 3 *
    (Complex.Gamma (z + ((64 * n + 1 : ℕ) : ℂ)) / Complex.Gamma (z + ((37 * n + 1 : ℕ) : ℂ))) ^ 3 *
    (∏ u ∈ Icc (1 : ℕ) 10,
      (Complex.Gamma (z + (((1 + u) * n : ℕ) : ℂ)) / Complex.Gamma (z + (((36 - u) * n + 1 : ℕ) : ℂ)))) *
    Complex.cos ((π : ℂ) * z)

/- ### Part 5A: Complex log and Stirling formula -/

lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := fun h ↦ by simp [h] at hz

lemma log_mul_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    Complex.log (z * w) = Complex.log z + Complex.log w := by
  have h1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have h2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  exact Complex.log_mul (ne_zero_of_re_pos hz) (ne_zero_of_re_pos hw) ⟨by linarith, by linarith⟩

lemma arg_eq_arctan {z : ℂ} (hz : 0 < z.re) : Complex.arg z = Real.arctan (z.im / z.re) := by
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← Complex.tan_arg, Real.arctan_tan h.1 h.2]

noncomputable def stirDiff (s : ℂ) : ℂ := (s + 1 / 2) * Complex.log (1 + 1 / s) - 1
noncomputable def stirRem (s : ℂ) : ℂ := ∑' k : ℕ, stirDiff (s + (k : ℂ))

lemma norm_stirDiff_le {s : ℂ} (hs : 2 ≤ ‖s‖) : ‖stirDiff s‖ ≤ 2 / ‖s‖ ^ 2 := by
  have hs0 : s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hw : ‖(1 : ℂ) / s‖ ≤ 1 / 2 := by rw [one_div, norm_inv]; exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hlt : ‖(1 : ℂ) / s‖ < 1 := hw.trans_lt (by norm_num)
  have htay := Complex.norm_log_sub_logTaylor_le 2 hlt
  have ht3 : Complex.logTaylor 3 (1 / s) = 1 / s - (1 / s) ^ 2 / 2 := by
    simp only [Complex.logTaylor_succ, Complex.logTaylor_zero, Pi.add_apply]; norm_num; ring
  rw [ht3] at htay
  have hinv : (1 - ‖(1 : ℂ) / s‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hrem : ‖Complex.log (1 + 1 / s) - (1 / s - (1 / s) ^ 2 / 2)‖ ≤ (2 / 3) * (1 / ‖s‖ ^ 3) := by
    refine htay.trans ?_
    have hpow : ‖(1 : ℂ) / s‖ ^ 3 = 1 / ‖s‖ ^ 3 := by simp [one_div, inv_pow]
    rw [hpow]; nlinarith [show (0 : ℝ) ≤ 1 / ‖s‖ ^ 3 by positivity]
  have hsplit : stirDiff s = (s + 1 / 2) * (Complex.log (1 + 1 / s) - (1 / s - (1 / s) ^ 2 / 2)) - 1 / (4 * s ^ 2) := by
    unfold stirDiff; field_simp [hs0]; ring
  rw [hsplit]
  have hs_half : ‖s + 1 / 2‖ ≤ (5 / 4) * ‖s‖ := by
    refine (norm_add_le s (1 / 2)).trans ?_
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  have h1 : ‖(s + 1 / 2) * (Complex.log (1 + 1 / s) - (1 / s - (1 / s) ^ 2 / 2))‖ ≤ (5 / 6) * (1 / ‖s‖ ^ 2) := by
    rw [norm_mul]
    calc ‖s + 1 / 2‖ * ‖Complex.log (1 + 1 / s) - (1 / s - (1 / s) ^ 2 / 2)‖
        ≤ ((5 / 4) * ‖s‖) * ((2 / 3) * (1 / ‖s‖ ^ 3)) := mul_le_mul hs_half hrem (norm_nonneg _) (by positivity)
      _ = (5 / 6) * (1 / ‖s‖ ^ 2) := by field_simp [show (‖s‖ : ℝ) ≠ 0 by linarith]; ring
  have h2 : ‖(1 : ℂ) / (4 * s ^ 2)‖ = (1 / 4) * (1 / ‖s‖ ^ 2) := by
    simp only [norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_pow]; ring
  rw [show (2 : ℝ) / ‖s‖ ^ 2 = 2 * (1 / ‖s‖ ^ 2) by ring]
  exact (norm_sub_le _ _).trans (by rw [h2]; linarith [show (0 : ℝ) ≤ 1 / ‖s‖ ^ 2 by positivity])

lemma norm_add_nat_ge {s : ℂ} (hre : 0 < s.re) (k : ℕ) : ‖s‖ ≤ ‖s + (k : ℂ)‖ := by
  have hsq : ‖s‖ ^ 2 ≤ ‖s + (k : ℂ)‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, add_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  nlinarith [norm_nonneg s, norm_nonneg (s + (k : ℂ))]

lemma norm_add_nat_sq_ge {s : ℂ} (hre : 0 < s.re) (k : ℕ) : ‖s‖ ^ 2 + (k : ℝ) ^ 2 ≤ ‖s + (k : ℂ)‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, add_zero]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

lemma hasSum_stirTel {s : ℂ} (hs : 2 ≤ ‖s‖) :
    HasSum (fun k : ℕ ↦ 4 * (1 / (‖s‖ + k) - 1 / (‖s‖ + (k + 1 : ℕ)))) (4 / ‖s‖) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
    rw [mul_nonneg_iff_of_pos_left (by norm_num), sub_nonneg]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; linarith))]
  have htel : ∀ N : ℕ, ∑ k ∈ range N, 4 * (1 / (‖s‖ + k) - 1 / (‖s‖ + (k + 1 : ℕ))) = 4 / ‖s‖ - 4 / (‖s‖ + N) := by
    intro N; induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; push_cast; ring
  simp_rw [htel]
  have ht : Tendsto (fun N : ℕ ↦ (4 : ℝ) / (‖s‖ + N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ (‖s‖) tendsto_natCast_atTop_atTop)
  simpa using (tendsto_const_nhds (x := 4 / ‖s‖)).sub ht

lemma summable_stirDiff {s : ℂ} (hre : 0 < s.re) (hs : 2 ≤ ‖s‖) : Summable (fun k : ℕ ↦ stirDiff (s + (k : ℂ))) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ if k = 0 then 2 / ‖s‖ ^ 2 else 4 * (1 / (‖s‖ + (k - 1 : ℕ)) - 1 / (‖s‖ + k))) ?_ ?_
  · rw [← summable_nat_add_iff 1]
    exact (hasSum_stirTel hs).summable.congr fun k ↦ by simp
  · intro k
    have hbd := norm_stirDiff_le (hs.trans (norm_add_nat_ge hre k))
    split_ifs with hk
    · subst hk; simpa using hbd
    · refine hbd.trans ?_
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ k)
      rw [hsub]
      have hd1 : 0 < ‖s‖ + ((k : ℝ) - 1) := by linarith
      have hd2 : 0 < ‖s‖ + k := by linarith
      have hsq := norm_add_nat_sq_ge hre k
      rw [div_sub_div _ _ hd1.ne' hd2.ne', show 1 * (‖s‖ + k) - (‖s‖ + ((k : ℝ) - 1)) * 1 = 1 by ring,
        ← mul_div_assoc, mul_one, div_le_div_iff₀ (by nlinarith : 0 < ‖s + (k : ℂ)‖ ^ 2) (mul_pos hd1 hd2)]
      nlinarith [sq_nonneg (‖s‖ - k)]

lemma norm_stirRem_le {s : ℂ} (hre : 0 < s.re) (hs : 2 ≤ ‖s‖) : ‖stirRem s‖ ≤ 6 / ‖s‖ := by
  have hsum := summable_stirDiff hre hs
  have htel := hasSum_stirTel hs
  have hsplit := hsum.norm.sum_add_tsum_nat_add 1
  simp only [sum_range_one, Nat.cast_zero, add_zero] at hsplit
  have htail : ∑' k : ℕ, ‖stirDiff (s + ((k + 1 : ℕ) : ℂ))‖ ≤ 4 / ‖s‖ := by
    rw [← htel.tsum_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (hsum.norm.comp_injective (add_left_injective 1)) htel.summable
    refine (norm_stirDiff_le (hs.trans (norm_add_nat_ge hre (k + 1)))).trans ?_
    have hd1 : 0 < ‖s‖ + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hd2 : 0 < ‖s‖ + (k + 1 : ℕ) := by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
    have hsq := norm_add_nat_sq_ge hre (k + 1)
    rw [div_sub_div _ _ hd1.ne' hd2.ne', show 1 * (‖s‖ + ((k + 1 : ℕ) : ℝ)) - (‖s‖ + k) * 1 = 1 by push_cast; ring,
      ← mul_div_assoc, mul_one, div_le_div_iff₀ (by nlinarith : 0 < ‖s + ((k + 1 : ℕ) : ℂ)‖ ^ 2) (mul_pos hd1 hd2)]
    push_cast at hsq ⊢; nlinarith [sq_nonneg (‖s‖ - ((k : ℝ) + 1))]
  have h0 : ‖stirDiff s‖ ≤ 1 / ‖s‖ := (norm_stirDiff_le hs).trans (by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith)
  calc ‖stirRem s‖ ≤ ∑' k : ℕ, ‖stirDiff (s + (k : ℂ))‖ := norm_tsum_le_tsum_norm hsum.norm
    _ = ‖stirDiff s‖ + ∑' k : ℕ, ‖stirDiff (s + ((k + 1 : ℕ) : ℂ))‖ := hsplit.symm
    _ ≤ 1 / ‖s‖ + 4 / ‖s‖ := add_le_add h0 htail
    _ ≤ 6 / ‖s‖ := by rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by linarith)

theorem Gamma_stirling {s : ℂ} (hre : 0 < s.re) (hs : 2 ≤ ‖s‖) :
    Complex.Gamma s = ((Real.sqrt (2 * π) : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * Complex.log s - s + stirRem s) := by
  let F (z : ℂ) : ℂ := Complex.Gamma z * Complex.exp (-((z - 1 / 2) * Complex.log z - z + stirRem z))
  have hper : ∀ z : ℂ, 0 < z.re → 2 ≤ ‖z‖ → F (z + 1) = F z := fun z hzr hzn ↦ by
    have hz0 := ne_zero_of_re_pos hzr
    have h1r : 0 < (1 + 1 / z).re := by
      simp only [add_re, one_re, one_div, inv_re]
      linarith [div_pos hzr (Complex.normSq_pos.mpr hz0)]
    have hlog : Complex.log (z + 1) = Complex.log z + Complex.log (1 + 1 / z) := by
      rw [show z + 1 = z * (1 + 1 / z) by field_simp [hz0], log_mul_re_pos hzr h1r]
    have hrem : stirRem z = stirDiff z + stirRem (z + 1) := by
      unfold stirRem
      have h := (summable_stirDiff hzr hzn).sum_add_tsum_nat_add 1
      simp only [sum_range_one, Nat.cast_zero, add_zero] at h
      rw [← h]; congr 1; exact tsum_congr fun k ↦ by congr 1; push_cast; ring
    dsimp only [F]; rw [Complex.Gamma_add_one z hz0, mul_comm z, mul_assoc]; congr 1
    calc z * Complex.exp (-((z + 1 - 1 / 2) * Complex.log (z + 1) - (z + 1) + stirRem (z + 1)))
        = Complex.exp (Complex.log z) * Complex.exp (-((z + 1 - 1 / 2) * Complex.log (z + 1) - (z + 1) + stirRem (z + 1))) := by
          rw [Complex.exp_log hz0]
      _ = Complex.exp (Complex.log z + -((z + 1 - 1 / 2) * Complex.log (z + 1) - (z + 1) + stirRem (z + 1))) :=
          (Complex.exp_add _ _).symm
      _ = _ := by congr 1; rw [hlog, hrem]; unfold stirDiff; ring
  have hshift : ∀ N : ℕ, F (s + (N : ℂ)) = F s := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.cast_succ, ← add_assoc, hper _ (by simp; linarith [Nat.cast_nonneg (α := ℝ) N]) (hs.trans (norm_add_nat_ge hre N)), ih]
  have htend : Tendsto (fun N : ℕ ↦ F (s + ((N + 1 : ℕ) : ℂ))) atTop (𝓝 ((Real.sqrt (2 * π) : ℝ) : ℂ)) := by
    have hGne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
    have hr1 : Tendsto (fun N : ℕ ↦ Complex.Gamma (s + ((N + 1 : ℕ) : ℂ)) /
        (Complex.exp (s * Complex.log (N : ℂ)) * (N.factorial : ℂ))) atTop (𝓝 1) := by
      have hmul := ((Complex.GammaSeq_tendsto_Gamma s).inv₀ hGne).const_mul (Complex.Gamma s)
      rw [mul_inv_cancel₀ hGne] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      have hprod : Complex.Gamma (s + ((N + 1 : ℕ) : ℂ)) = (∏ k ∈ range (N + 1), (s + (k : ℂ))) * Complex.Gamma s := by
        clear hmul hN hNne hfac; induction N with
        | zero => simp [Complex.Gamma_add_one s (ne_zero_of_re_pos hre)]
        | succ k ih =>
          rw [prod_range_succ, mul_right_comm, ← ih, mul_comm (Complex.Gamma _),
            show s + ((k + 1 + 1 : ℕ) : ℂ) = (s + ((k + 1 : ℕ) : ℂ)) + 1 by push_cast; ring,
            Complex.Gamma_add_one _ (ne_zero_of_re_pos (by simp; positivity))]
      have hpne : (∏ k ∈ range (N + 1), (s + (k : ℂ))) ≠ 0 :=
        prod_ne_zero_iff.mpr fun k _ ↦ ne_zero_of_re_pos (by simp; positivity)
      unfold Complex.GammaSeq
      rw [hprod, Complex.cpow_def_of_ne_zero hNne, mul_comm (Complex.log _)]
      field_simp [hpne, hfac, Complex.exp_ne_zero]
    have hr2 : Tendsto (fun N : ℕ ↦ (N.factorial : ℂ) /
        (((Real.sqrt (2 * π) : ℝ) : ℂ) * Complex.exp (((N : ℂ) + 1 / 2) * Complex.log (N : ℂ) - (N : ℂ)))) atTop (𝓝 1) := by
      have hsr : Tendsto (fun N : ℕ ↦ (N.factorial : ℝ) / (Real.sqrt (2 * (N : ℝ) * π) * ((N : ℝ) / Real.exp 1) ^ N)) atTop (𝓝 1) := by
        have h := Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt π)
        rw [div_self (by positivity)] at h
        refine h.congr fun N ↦ ?_
        unfold Stirling.stirlingSeq
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * N), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]; ring
      refine ((Complex.continuous_ofReal.tendsto 1).comp hsr).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      simp only [Function.comp_apply, ofReal_div, ofReal_natCast, ofReal_mul]; congr 1
      have hsq : Real.sqrt (2 * (N : ℝ) * π) = Real.sqrt (2 * π) * Real.sqrt N := by
        rw [show 2 * (N : ℝ) * π = 2 * π * N by ring, Real.sqrt_mul (by positivity)]
      have hexp : Real.sqrt (N : ℝ) * ((N : ℝ) / Real.exp 1) ^ N = Real.exp (((N : ℝ) + 1 / 2) * Real.log N - N) := by
        rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hNp,
          show (N : ℝ) ^ N = Real.exp (N * Real.log N) by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hNp, mul_comm],
          ← mul_div_assoc, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
      rw [← ofReal_mul, hsq, mul_assoc, hexp, ofReal_mul, ofReal_exp]; congr 2; push_cast; rfl
    have hr3 : Tendsto (fun N : ℕ ↦ Complex.exp ((s + (N : ℂ) + 1 / 2) * Complex.log (N : ℂ) - (N : ℂ) -
        ((s + ((N + 1 : ℕ) : ℂ) - 1 / 2) * Complex.log (s + ((N + 1 : ℕ) : ℂ)) -
          (s + ((N + 1 : ℕ) : ℂ)) + stirRem (s + ((N + 1 : ℕ) : ℂ))))) atTop (𝓝 1) := by
      suffices h : Tendsto (fun N : ℕ ↦ (s + (N : ℂ) + 1 / 2) * Complex.log (N : ℂ) - (N : ℂ) -
          ((s + ((N + 1 : ℕ) : ℂ) - 1 / 2) * Complex.log (s + ((N + 1 : ℕ) : ℂ)) -
            (s + ((N + 1 : ℕ) : ℂ)) + stirRem (s + ((N + 1 : ℕ) : ℂ)))) atTop (𝓝 0) by
        simpa only [Function.comp_def, Complex.exp_zero] using (Complex.continuous_exp.tendsto 0).comp h
      have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have ht1 : Tendsto (fun N : ℕ ↦ (s + 1) - (s + (N : ℂ) + 1 / 2) * Complex.log (1 + (s + 1) / (N : ℂ))) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by simpa using hinv.const_mul (2 * ‖s + 1‖ ^ 2 + (3 / 2) * ‖s + 1 / 2‖ * ‖s + 1‖))
        obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * (‖s + 1‖ + 1))
        filter_upwards [eventually_ge_atTop (max N0 1)] with N hN
        have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        have hNge : 2 * (‖s + 1‖ + 1) < (N : ℝ) := hN0.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
        set u : ℂ := (s + 1) / (N : ℂ)
        have hu : ‖u‖ ≤ 1 / 2 := by simp only [u, norm_div, Complex.norm_natCast]; rw [div_le_iff₀ hNp]; linarith
        have heq : (s + 1) - (s + (N : ℂ) + 1 / 2) * Complex.log (1 + u) =
            -((N : ℂ) * (Complex.log (1 + u) - u)) - (s + 1 / 2) * Complex.log (1 + u) := by
          have hNu : (N : ℂ) * u = s + 1 := by simp only [u]; field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]
          calc (s + 1) - (s + (N : ℂ) + 1 / 2) * Complex.log (1 + u)
              = (N : ℂ) * u - (s + (N : ℂ) + 1 / 2) * Complex.log (1 + u) := by rw [hNu]
            _ = _ := by ring
        rw [heq]
        have hb1 : ‖(N : ℂ) * (Complex.log (1 + u) - u)‖ ≤ 2 * ‖s + 1‖ ^ 2 * (1 / (N : ℝ)) := by
          rw [norm_mul, Complex.norm_natCast]
          have h1 := Complex.norm_log_one_add_sub_self_le (hu.trans_lt (by norm_num))
          have h2 : (1 - ‖u‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          have hu2 : ‖u‖ ^ 2 = ‖s + 1‖ ^ 2 / (N : ℝ) ^ 2 := by simp [u, div_pow]
          have h3 : ‖Complex.log (1 + u) - u‖ ≤ ‖s + 1‖ ^ 2 / (N : ℝ) ^ 2 := by
            rw [← hu2]; exact h1.trans (by nlinarith [sq_nonneg ‖u‖])
          calc (N : ℝ) * ‖Complex.log (1 + u) - u‖ ≤ (N : ℝ) * (‖s + 1‖ ^ 2 / (N : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left h3 hNp.le
            _ ≤ 2 * ‖s + 1‖ ^ 2 * (1 / (N : ℝ)) := by field_simp [hNp.ne']; nlinarith [sq_nonneg ‖s + 1‖]
        have hb2 : ‖(s + 1 / 2) * Complex.log (1 + u)‖ ≤ (3 / 2) * ‖s + 1 / 2‖ * ‖s + 1‖ * (1 / (N : ℝ)) := by
          rw [norm_mul]
          have h1 := Complex.norm_log_one_add_half_le_self hu
          have hu_n : ‖u‖ = ‖s + 1‖ / (N : ℝ) := by simp [u]
          rw [hu_n] at h1
          calc ‖s + 1 / 2‖ * ‖Complex.log (1 + u)‖ ≤ ‖s + 1 / 2‖ * ((3 / 2) * (‖s + 1‖ / (N : ℝ))) :=
                mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
            _ = _ := by ring
        exact (norm_sub_le _ _).trans (by rw [norm_neg]; simp only [one_div] at hb1 hb2 ⊢; linarith)
      have ht2 : Tendsto (fun N : ℕ ↦ stirRem (s + ((N + 1 : ℕ) : ℂ))) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by simpa using hinv.const_mul 6)
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hbd := norm_stirRem_le (by simp; positivity) (hs.trans (norm_add_nat_ge hre (N + 1)))
        refine hbd.trans ?_
        have hNle : (N : ℝ) ≤ ‖s + ((N + 1 : ℕ) : ℂ)‖ := by
          calc (N : ℝ) ≤ (s + ((N + 1 : ℕ) : ℂ)).re := by simp; linarith
            _ ≤ _ := Complex.re_le_norm _
        rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hN) hNle
      have hsub : Tendsto (fun N : ℕ ↦ ((s + 1) - (s + (N : ℂ) + 1 / 2) * Complex.log (1 + (s + 1) / (N : ℂ))) -
          stirRem (s + ((N + 1 : ℕ) : ℂ))) atTop (𝓝 0) := by simpa using ht1.sub ht2
      refine hsub.congr' ?_
      obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * (‖s + 1‖ + 1))
      filter_upwards [eventually_ge_atTop (max N0 1)] with N hN
      have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1r : 0 < (1 + (s + 1) / (N : ℂ)).re := by
        have hNge : 2 * (‖s + 1‖ + 1) < (N : ℝ) := hN0.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
        have hnorm : ‖(s + 1) / (N : ℂ)‖ ≤ 1 / 2 := by simp; rw [div_le_iff₀ hNp]; linarith
        have := (Complex.abs_re_le_norm _).trans hnorm
        simp only [add_re, one_re]; linarith [(abs_le.mp this).1]
      have hlog : Complex.log (s + ((N + 1 : ℕ) : ℂ)) = Complex.log (N : ℂ) + Complex.log (1 + (s + 1) / (N : ℂ)) := by
        rw [show s + ((N + 1 : ℕ) : ℂ) = (N : ℂ) * (1 + (s + 1) / (N : ℂ)) by field_simp [hNne]; push_cast; ring]
        exact log_mul_re_pos (by simp [hNp]) h1r
      rw [hlog]; push_cast; ring
    have hprod := (((hr1.mul hr2).mul hr3).const_mul ((Real.sqrt (2 * π) : ℝ) : ℂ))
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hsq : ((Real.sqrt (2 * π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    dsimp only [F]
    calc ((Real.sqrt (2 * π) : ℝ) : ℂ) *
            (Complex.Gamma (s + ((N + 1 : ℕ) : ℂ)) / (Complex.exp (s * Complex.log (N : ℂ)) * (N.factorial : ℂ)) *
              ((N.factorial : ℂ) / (((Real.sqrt (2 * π) : ℝ) : ℂ) *
                Complex.exp (((N : ℂ) + 1 / 2) * Complex.log (N : ℂ) - (N : ℂ)))) *
              Complex.exp ((s + (N : ℂ) + 1 / 2) * Complex.log (N : ℂ) - (N : ℂ) -
                ((s + ((N + 1 : ℕ) : ℂ) - 1 / 2) * Complex.log (s + ((N + 1 : ℕ) : ℂ)) -
                  (s + ((N + 1 : ℕ) : ℂ)) + stirRem (s + ((N + 1 : ℕ) : ℂ)))))
        = Complex.Gamma (s + ((N + 1 : ℕ) : ℂ)) *
            (Complex.exp ((s + (N : ℂ) + 1 / 2) * Complex.log (N : ℂ) - (N : ℂ) -
                ((s + ((N + 1 : ℕ) : ℂ) - 1 / 2) * Complex.log (s + ((N + 1 : ℕ) : ℂ)) -
                  (s + ((N + 1 : ℕ) : ℂ)) + stirRem (s + ((N + 1 : ℕ) : ℂ)))) /
              (Complex.exp (s * Complex.log (N : ℂ)) * Complex.exp (((N : ℂ) + 1 / 2) * Complex.log (N : ℂ) - (N : ℂ)))) := by
          field_simp [hfac, hsq, Complex.exp_ne_zero]
      _ = _ := by rw [← Complex.exp_add, ← Complex.exp_sub]; congr 2; ring
  have hFs : F s = ((Real.sqrt (2 * π) : ℝ) : ℂ) := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun N ↦ (hshift (N + 1)).symm) htend
  calc Complex.Gamma s = F s * Complex.exp ((s - 1 / 2) * Complex.log s - s + stirRem s) := by
        dsimp only [F]; rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = _ := by rw [hFs]

lemma Gamma_stirling_add_one {s : ℂ} (hre : 0 < s.re) (hs : 2 ≤ ‖s‖) :
    Complex.Gamma (s + 1) = ((Real.sqrt (2 * π) : ℝ) : ℂ) * Complex.exp ((s + 1 / 2) * Complex.log s - s + stirRem s) := by
  have hs0 := ne_zero_of_re_pos hre
  rw [Complex.Gamma_add_one s hs0, Gamma_stirling hre hs, mul_left_comm]
  congr 1
  calc s * Complex.exp ((s - 1 / 2) * Complex.log s - s + stirRem s)
      = Complex.exp (Complex.log s) * Complex.exp ((s - 1 / 2) * Complex.log s - s + stirRem s) := by rw [Complex.exp_log hs0]
    _ = Complex.exp (Complex.log s + ((s - 1 / 2) * Complex.log s - s + stirRem s)) := (Complex.exp_add _ _).symm
    _ = _ := by congr 1; ring

lemma factorial_stirling {m : ℕ} (hm : 2 ≤ m) :
    (m.factorial : ℂ) = ((Real.sqrt (2 * π) : ℝ) : ℂ) * Complex.exp (((m : ℂ) + 1 / 2) * Complex.log (m : ℂ) - (m : ℂ) + stirRem (m : ℂ)) := by
  rw [← Complex.Gamma_nat_eq_factorial]
  exact Gamma_stirling_add_one (by simp; omega) (by rw [Complex.norm_natCast]; exact_mod_cast hm)

/- ### Part 5B: Saddle potential and derivatives -/

noncomputable def wPot (z : ℂ) : ℂ :=
  I * (π : ℂ) + I * (π : ℂ) * z +
    (∑ u ∈ Icc (1 : ℕ) 10, (((35 - 2 * u : ℕ) : ℂ) * Complex.log ((35 - 2 * u : ℕ) : ℂ))) -
    162 * Complex.log 27 + 3 * z * Complex.log z + 3 * (27 - z) * Complex.log (27 - z) +
    3 * (z + 64) * Complex.log (z + 64) - 3 * (z + 37) * Complex.log (z + 37) +
    ∑ u ∈ Icc (1 : ℕ) 10, ((z + ((1 + u : ℕ) : ℂ)) * Complex.log (z + ((1 + u : ℕ) : ℂ)) -
      (z + ((36 - u : ℕ) : ℂ)) * Complex.log (z + ((36 - u : ℕ) : ℂ)))

noncomputable def dwPot (z : ℂ) : ℂ :=
  I * (π : ℂ) + 3 * Complex.log z - 3 * Complex.log (27 - z) + 3 * Complex.log (z + 64) -
    3 * Complex.log (z + 37) + ∑ u ∈ Icc (1 : ℕ) 10, (Complex.log (z + ((1 + u : ℕ) : ℂ)) - Complex.log (z + ((36 - u : ℕ) : ℂ)))

noncomputable def ddwPot (z : ℂ) : ℂ :=
  3 / z + 3 / (27 - z) + 3 / (z + 64) - 3 / (z + 37) +
    ∑ u ∈ Icc (1 : ℕ) 10, (1 / (z + ((1 + u : ℕ) : ℂ)) - 1 / (z + ((36 - u : ℕ) : ℂ)))

noncomputable def dddwPot (z : ℂ) : ℂ :=
  -3 / z ^ 2 + 3 / (27 - z) ^ 2 - 3 / (z + 64) ^ 2 + 3 / (z + 37) ^ 2 +
    ∑ u ∈ Icc (1 : ℕ) 10, (-1 / (z + ((1 + u : ℕ) : ℂ)) ^ 2 + 1 / (z + ((36 - u : ℕ) : ℂ)) ^ 2)

lemma hasDerivAt_mul_log_add {z c : ℂ} (hc : 0 < (z + c).re) :
    HasDerivAt (fun w : ℂ ↦ (w + c) * Complex.log (w + c)) (Complex.log (z + c) + 1) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w + c) 1 z := (hasDerivAt_id' z).add_const c
  have h2 : HasDerivAt (fun w : ℂ ↦ Complex.log (w + c)) (z + c)⁻¹ z := by
    have := (Complex.hasDerivAt_log (Or.inl hc)).comp z h1
    simpa [Function.comp_def] using this
  have h3 := h1.mul h2
  rw [show (1 : ℂ) * Complex.log (z + c) + (z + c) * (z + c)⁻¹ = Complex.log (z + c) + 1 by
    rw [one_mul, mul_inv_cancel₀ (ne_zero_of_re_pos hc)]] at h3
  exact h3

lemma hasDerivAt_wPot {z : ℂ} (h0 : 0 < z.re) (h27 : z.re < 27) : HasDerivAt wPot (dwPot z) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ I * (π : ℂ) + I * (π : ℂ) * w) (I * (π : ℂ)) z := by
    simpa using ((hasDerivAt_id' z).const_mul (I * (π : ℂ))).const_add (I * (π : ℂ))
  have h2 : HasDerivAt (fun w : ℂ ↦ 3 * w * Complex.log w) (3 * (Complex.log z + 1)) z := by
    have h := (hasDerivAt_mul_log_add (c := 0) (by simpa using h0)).const_mul (3 : ℂ)
    rw [add_zero] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp; ring)
  have h3 : HasDerivAt (fun w : ℂ ↦ 3 * (27 - w) * Complex.log (27 - w)) (-3 * (Complex.log (27 - z) + 1)) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ (27 : ℂ) - w) (-1) z := by
      rw [show (-1 : ℂ) = 0 - 1 by ring]; exact (hasDerivAt_const z (27 : ℂ)).fun_sub (hasDerivAt_id' z)
    have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (27 - w)) ((27 - z)⁻¹ * -1) z :=
      (Complex.hasDerivAt_log (Or.inl (by simp; linarith : 0 < ((27 : ℂ) - z).re))).comp z hlin
    have hm := (hlin.mul hlog).const_mul (3 : ℂ)
    have hval : (3 : ℂ) * (-1 * Complex.log (27 - z) + (27 - z) * ((27 - z)⁻¹ * -1)) = -3 * (Complex.log (27 - z) + 1) := by
      have hne : (27 : ℂ) - z ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
      field_simp [hne]; ring
    rw [hval] at hm
    exact hm.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by dsimp only [Pi.mul_apply]; ring)
  have h4 := (hasDerivAt_mul_log_add (c := 64) (by simp; linarith)).const_mul (3 : ℂ)
  have h5 := (hasDerivAt_mul_log_add (c := 37) (by simp; linarith)).const_mul (3 : ℂ)
  have h6 : HasDerivAt (fun w : ℂ ↦ ∑ u ∈ Icc (1 : ℕ) 10,
      ((w + ((1 + u : ℕ) : ℂ)) * Complex.log (w + ((1 + u : ℕ) : ℂ)) -
       (w + ((36 - u : ℕ) : ℂ)) * Complex.log (w + ((36 - u : ℕ) : ℂ))))
      (∑ u ∈ Icc (1 : ℕ) 10, (Complex.log (z + ((1 + u : ℕ) : ℂ)) - Complex.log (z + ((36 - u : ℕ) : ℂ)))) z := by
    refine HasDerivAt.fun_sum fun u _ ↦ ?_
    simpa [add_sub_add_right_eq_sub] using
      (hasDerivAt_mul_log_add (c := ((1 + u : ℕ) : ℂ)) (by simp; positivity)).fun_sub
        (hasDerivAt_mul_log_add (c := ((36 - u : ℕ) : ℂ)) (by simp; positivity))
  have htot := ((((((h1.add_const (∑ u ∈ Icc (1 : ℕ) 10, (((35 - 2 * u : ℕ) : ℂ) * Complex.log ((35 - 2 * u : ℕ) : ℂ)))).sub_const
    (162 * Complex.log 27)).fun_add h2).fun_add h3).fun_add h4).fun_sub h5).fun_add h6
  have hval : I * (π : ℂ) + 3 * (Complex.log z + 1) + -3 * (Complex.log (27 - z) + 1) +
      3 * (Complex.log (z + 64) + 1) - 3 * (Complex.log (z + 37) + 1) +
      ∑ u ∈ Icc (1 : ℕ) 10, (Complex.log (z + ((1 + u : ℕ) : ℂ)) - Complex.log (z + ((36 - u : ℕ) : ℂ))) = dwPot z := by
    unfold dwPot; ring
  rw [hval] at htot
  exact htot.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by unfold wPot; ring)

lemma hasDerivAt_dwPot {z : ℂ} (h0 : 0 < z.re) (h27 : z.re < 27) : HasDerivAt dwPot (ddwPot z) z := by
  have hl : ∀ c : ℂ, 0 < (z + c).re → HasDerivAt (fun w : ℂ ↦ Complex.log (w + c)) (1 / (z + c)) z := fun c hc ↦ by
    have := (Complex.hasDerivAt_log (Or.inl hc)).comp z ((hasDerivAt_id' z).add_const c)
    simpa [one_div, Function.comp_def] using this
  have hl27 : HasDerivAt (fun w : ℂ ↦ Complex.log (27 - w)) (-(1 / (27 - z))) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ (27 : ℂ) - w) (-1) z := by
      rw [show (-1 : ℂ) = 0 - 1 by ring]; exact (hasDerivAt_const z (27 : ℂ)).fun_sub (hasDerivAt_id' z)
    have h := (Complex.hasDerivAt_log (Or.inl (by simp; linarith : 0 < ((27 : ℂ) - z).re))).comp z hlin
    rw [show (27 - z)⁻¹ * -1 = -(1 / (27 - z)) by ring] at h; exact h
  have h5 := HasDerivAt.fun_sum fun u (_ : u ∈ Icc (1 : ℕ) 10) ↦
    (hl ((1 + u : ℕ) : ℂ) (by simp; positivity)).fun_sub (hl ((36 - u : ℕ) : ℂ) (by simp; positivity))
  have htot := (((((hasDerivAt_const z (I * (π : ℂ))).fun_add ((Complex.hasDerivAt_log (Or.inl h0)).const_mul 3)).fun_sub
    (hl27.const_mul 3)).fun_add ((hl 64 (by simp; linarith)).const_mul 3)).fun_sub ((hl 37 (by simp; linarith)).const_mul 3)).fun_add h5
  have hval : 0 + 3 * z⁻¹ - 3 * -(1 / (27 - z)) + 3 * (1 / (z + 64)) - 3 * (1 / (z + 37)) +
      ∑ u ∈ Icc (1 : ℕ) 10, (1 / (z + ((1 + u : ℕ) : ℂ)) - 1 / (z + ((36 - u : ℕ) : ℂ))) = ddwPot z := by
    unfold ddwPot; ring
  rw [hval] at htot; exact htot

lemma hasDerivAt_ddwPot {z : ℂ} (h0 : 0 < z.re) (h27 : z.re < 27) : HasDerivAt ddwPot (dddwPot z) z := by
  have hi : ∀ a c : ℂ, 0 < (z + c).re → HasDerivAt (fun w : ℂ ↦ a / (w + c)) (-a / (z + c) ^ 2) z := fun a c hc ↦ by
    have h := (hasDerivAt_const z a).fun_div ((hasDerivAt_id' z).add_const c) (ne_zero_of_re_pos hc)
    rw [show (0 * (z + c) - a * 1) / (z + c) ^ 2 = -a / (z + c) ^ 2 by ring] at h; exact h
  have hi27 : HasDerivAt (fun w : ℂ ↦ (3 : ℂ) / (27 - w)) (3 / (27 - z) ^ 2) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ (27 : ℂ) - w) (-1) z := by
      rw [show (-1 : ℂ) = 0 - 1 by ring]; exact (hasDerivAt_const z (27 : ℂ)).fun_sub (hasDerivAt_id' z)
    have h := (hasDerivAt_const z (3 : ℂ)).fun_div hlin (ne_zero_of_re_pos (by simp; linarith))
    rw [show (0 * (27 - z) - 3 * -1) / (27 - z) ^ 2 = 3 / (27 - z) ^ 2 by ring] at h; exact h
  have hi0 : HasDerivAt (fun w : ℂ ↦ (3 : ℂ) / w) (-3 / z ^ 2) z := by
    have h := hi 3 0 (by simpa using h0); rw [add_zero] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp)
  have h5 := HasDerivAt.fun_sum fun u (_ : u ∈ Icc (1 : ℕ) 10) ↦
    (hi 1 ((1 + u : ℕ) : ℂ) (by simp; positivity)).fun_sub (hi 1 ((36 - u : ℕ) : ℂ) (by simp; positivity))
  have htot := (((hi0.fun_add hi27).fun_add (hi 3 64 (by simp; linarith))).fun_sub (hi 3 37 (by simp; linarith))).fun_add h5
  have hval : -3 / z ^ 2 + 3 / (27 - z) ^ 2 + -3 / (z + 64) ^ 2 - -3 / (z + 37) ^ 2 +
      ∑ u ∈ Icc (1 : ℕ) 10, (-1 / (z + ((1 + u : ℕ) : ℂ)) ^ 2 - -1 / (z + ((36 - u : ℕ) : ℂ)) ^ 2) = dddwPot z := by
    unfold dddwPot
    have hs : ∑ u ∈ Icc (1 : ℕ) 10, (-1 / (z + ((1 + u : ℕ) : ℂ)) ^ 2 - -1 / (z + ((36 - u : ℕ) : ℂ)) ^ 2) =
        ∑ u ∈ Icc (1 : ℕ) 10, (-1 / (z + ((1 + u : ℕ) : ℂ)) ^ 2 + 1 / (z + ((36 - u : ℕ) : ℂ)) ^ 2) :=
      sum_congr rfl fun _ _ ↦ by ring
    rw [hs]; ring
  rw [hval] at htot; exact htot

/- ### Part 5C: Exact Gaussian-integer certificate and saddle point -/

def gMul : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ | (a1, a2), (b1, b2) => (a1 * b1 - a2 * b2, a1 * b2 + a2 * b1)
def gPow (a : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => let h := gPow a ((n + 1) / 2); let s := gMul h h; if (n + 1) % 2 = 0 then s else gMul a s
def gSq : ℤ × ℤ → ℤ | (a1, a2) => a1 * a1 + a2 * a2
noncomputable def toC (a : ℤ × ℤ) : ℂ := (a.1 : ℂ) + (a.2 : ℂ) * I

lemma toC_gMul (a b : ℤ × ℤ) : toC (gMul a b) = toC a * toC b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; unfold gMul toC; push_cast; ring_nf; rw [Complex.I_sq]; ring

lemma toC_gPow (a : ℤ × ℤ) (n : ℕ) : toC (gPow a n) = toC a ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [gPow, toC]
    | succ m =>
      rw [gPow]
      have hih := ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))
      split_ifs with hmod
      · rw [toC_gMul, hih, ← pow_add]; congr 1; omega
      · rw [toC_gMul, toC_gMul, hih, ← pow_add, ← pow_succ']; congr 1; omega

lemma normSq_toC (a : ℤ × ℤ) : Complex.normSq (toC a) = (gSq a : ℝ) := by
  rcases a with ⟨a1, a2⟩; unfold toC gSq; rw [Complex.normSq_apply]; simp

noncomputable def z284 : ℂ := (234790 : ℂ) / 10000 - ((33282 : ℂ) / 10000) * I

def zNumG : ℤ × ℤ :=
  let p0 := gMul (-1, 0) (gMul (gPow (234790, -33282) 3) (gPow (234790 + 640000, -33282) 3))
  (List.range 10).foldl (fun acc (k : ℕ) ↦ gMul acc (234790 + (2 + (k : ℤ)) * 10000, -33282)) p0
def zDenG : ℤ × ℤ :=
  let p0 := gMul (gPow (270000 - 234790, 33282) 3) (gPow (234790 + 370000, -33282) 3)
  (List.range 10).foldl (fun acc (k : ℕ) ↦ gMul acc (234790 + (35 - (k : ℤ)) * 10000, -33282)) p0
def wNumG : ℤ × ℤ :=
  let cnum : ℤ := (List.range 10).foldl (fun acc (k : ℕ) ↦ acc * ((33 - 2 * k : ℕ) : ℤ) ^ (33 - 2 * k)) 1
  let p0 := gMul (-cnum * (10000 : ℤ) ^ 78, 0) (gMul (gPow (270000 - 234790, 33282) 81) (gPow (234790 + 640000, -33282) 192))
  (List.range 10).foldl (fun acc (k : ℕ) ↦ gMul acc (gPow (234790 + (2 + (k : ℤ)) * 10000, -33282) (2 + k))) p0
def wDenG : ℤ × ℤ :=
  let p0 := gMul ((27 : ℤ) ^ 162, 0) (gPow (234790 + 370000, -33282) 111)
  (List.range 10).foldl (fun acc (k : ℕ) ↦ gMul acc (gPow (234790 + (35 - (k : ℤ)) * 10000, -33282) (35 - k))) p0

lemma gauss_cert :
    (gSq (zNumG.1 - zDenG.1, zNumG.2 - zDenG.2) * (100000 : ℤ) ^ 2 < gSq zDenG ∧ 0 < gSq zDenG) ∧
    (gSq wNumG * (68 * (10 : ℤ) ^ 97) ^ 2 < gSq wDenG ∧ 0 < gSq wDenG) ∧
    ((2718281829 : ℕ) ^ 455 < (10 : ℕ) ^ (9 * 455) * (68 * (10 : ℕ) ^ 97) ^ 2) ∧
    (9 * gSq wNumG * gSq wDenG < (gMul wNumG (wDenG.1, -wDenG.2)).2 ^ 2 * 100) := by
  exact ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩

lemma prod_Icc10 {α : Type*} [CommMonoid α] (f : ℕ → α) :
    ∏ u ∈ Icc (1 : ℕ) 10, f u = f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 * f 10 := by
  simp only [Finset.prod_Icc_succ_top (by norm_num : 1 ≤ _), Finset.Icc_self, Finset.prod_singleton]

lemma sum_Icc10 {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ u ∈ Icc (1 : ℕ) 10, f u = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ _), Finset.Icc_self, Finset.sum_singleton]

lemma arctan_bounds {t : ℝ} (ht : 0 ≤ t) : t / (1 + t ^ 2) ≤ Real.arctan t ∧ Real.arctan t ≤ t := by
  constructor
  · have hmono : MonotoneOn (fun y ↦ Real.arctan y - y / (1 + t ^ 2)) (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (Real.continuous_arctan.sub (continuous_id.div_const _)).continuousOn
        (fun x _ ↦ ((Real.hasDerivAt_arctan x).fun_sub ((hasDerivAt_id' x).div_const _)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      rw [((Real.hasDerivAt_arctan x).fun_sub ((hasDerivAt_id' x).div_const _)).deriv]
      have hm := interior_subset hx
      have : 1 / (1 + t ^ 2) ≤ 1 / (1 + x ^ 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [hm.1, hm.2])
      linarith
    have := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht; simp at this; linarith
  · have hmono : MonotoneOn (fun y ↦ y - Real.arctan y) (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (continuous_id.sub Real.continuous_arctan).continuousOn
        (fun x _ ↦ ((hasDerivAt_id' x).fun_sub (Real.hasDerivAt_arctan x)).differentiableAt.differentiableWithinAt)
        fun x _ ↦ ?_
      rw [((hasDerivAt_id' x).fun_sub (Real.hasDerivAt_arctan x)).deriv, one_div]
      linarith [inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x] : (1 : ℝ) ≤ 1 + x ^ 2)]
    have := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht; simp at this; linarith

lemma arctan_sub_le {a b : ℝ} (hab : a ≤ b) : Real.arctan b - Real.arctan a ≤ b - a := by
  have hmono : MonotoneOn (fun y ↦ y - Real.arctan y) (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (continuous_id.sub Real.continuous_arctan).continuousOn
      (fun x _ ↦ ((hasDerivAt_id' x).fun_sub (Real.hasDerivAt_arctan x)).differentiableAt.differentiableWithinAt)
      fun x _ ↦ ?_
    rw [((hasDerivAt_id' x).fun_sub (Real.hasDerivAt_arctan x)).deriv, one_div]
    linarith [inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x] : (1 : ℝ) ≤ 1 + x ^ 2)]
  have := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab; linarith

lemma exp_dwPot_z284 : Complex.exp (dwPot z284) = toC zNumG / toC zDenG := by
  have hre : (0 : ℝ) < z284.re := by unfold z284; simp
  have h27 : z284.re < 27 := by unfold z284; simp; norm_num
  have hexp_pow : ∀ (k : ℕ) (c : ℂ), 0 < c.re → Complex.exp ((k : ℂ) * Complex.log c) = c ^ k := fun k c hc ↦ by
    rw [Complex.exp_nat_mul, Complex.exp_log (ne_zero_of_re_pos hc)]
  have h1 : Complex.exp (dwPot z284) =
      (-1 : ℂ) * (z284 ^ 3 * (z284 + 64) ^ 3 * ∏ u ∈ Icc (1 : ℕ) 10, (z284 + ((1 + u : ℕ) : ℂ))) /
      ((27 - z284) ^ 3 * (z284 + 37) ^ 3 * ∏ u ∈ Icc (1 : ℕ) 10, (z284 + ((36 - u : ℕ) : ℂ))) := by
    unfold dwPot; simp only [Complex.exp_add, Complex.exp_sub, Complex.exp_sum]
    rw [show I * (π : ℂ) = (π : ℂ) * I by ring, Complex.exp_pi_mul_I,
      show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, hexp_pow 3 z284 hre, hexp_pow 3 (27 - z284) (by simp; linarith),
      hexp_pow 3 (z284 + 64) (by simp; linarith), hexp_pow 3 (z284 + 37) (by simp; linarith),
      prod_congr rfl fun u _ ↦ by
        rw [Complex.exp_log (ne_zero_of_re_pos (by simp; positivity)), Complex.exp_log (ne_zero_of_re_pos (by simp; positivity))],
      prod_div_distrib]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [h1]
  have hz : ∀ a : ℤ, toC (234790 + a * 10000, -33282) = 10000 * (z284 + (a : ℂ)) := fun a ↦ by
    unfold z284 toC; push_cast; ring
  have hz_add : ∀ k : ℕ, toC (234790 + (2 + (k : ℤ)) * 10000, -33282) = 10000 * (z284 + ((1 + (k + 1) : ℕ) : ℂ)) := fun k ↦ by
    unfold z284 toC; push_cast; ring
  have hz_sub : ∀ k : ℕ, k ≤ 9 → toC (234790 + (35 - (k : ℤ)) * 10000, -33282) = 10000 * (z284 + ((36 - (k + 1) : ℕ) : ℂ)) := fun k hk ↦ by
    rw [show ((36 - (k + 1) : ℕ) : ℂ) = 35 - (k : ℂ) by
      rw [show 36 - (k + 1) = 35 - k by omega, Nat.cast_sub (by omega)]; push_cast; rfl]
    unfold z284 toC; push_cast; ring
  have hz0 : toC (234790, -33282) = 10000 * z284 := by unfold z284 toC; push_cast; ring
  have hz27 : toC (270000 - 234790, 33282) = 10000 * (27 - z284) := by unfold z284 toC; push_cast; ring
  have hnum : toC zNumG = 10000 ^ 16 * ((-1 : ℂ) * (z284 ^ 3 * (z284 + 64) ^ 3 * ∏ u ∈ Icc (1 : ℕ) 10, (z284 + ((1 + u : ℕ) : ℂ)))) := by
    rw [prod_Icc10]; unfold zNumG
    rw [show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, toC_gMul, toC_gPow]
    rw [show toC (-1, 0) = (-1 : ℂ) by simp [toC], hz0, show (234790 + 640000 : ℤ) = 234790 + 64 * 10000 by decide, hz 64,
      hz_add 0, hz_add 1, hz_add 2, hz_add 3, hz_add 4, hz_add 5, hz_add 6, hz_add 7, hz_add 8, hz_add 9]
    push_cast; ring
  have hden : toC zDenG = 10000 ^ 16 * ((27 - z284) ^ 3 * (z284 + 37) ^ 3 * ∏ u ∈ Icc (1 : ℕ) 10, (z284 + ((36 - u : ℕ) : ℂ))) := by
    rw [prod_Icc10]; unfold zDenG
    rw [show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, toC_gMul, toC_gPow]
    rw [hz27, show (234790 + 370000 : ℤ) = 234790 + 37 * 10000 by decide, hz 37,
      hz_sub 0 (by omega), hz_sub 1 (by omega), hz_sub 2 (by omega), hz_sub 3 (by omega), hz_sub 4 (by omega),
      hz_sub 5 (by omega), hz_sub 6 (by omega), hz_sub 7 (by omega), hz_sub 8 (by omega), hz_sub 9 (by omega)]
    push_cast; ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 16 (by norm_num))]

lemma norm_dwPot_z284_le : ‖dwPot z284‖ ≤ 2 / 100000 := by
  have hre : z284.re = 23479 / 1000 := by unfold z284; simp; norm_num
  have him : z284.im = -33282 / 10000 := by unfold z284; simp; norm_num
  have harg : ∀ a : ℝ, 0 ≤ a → (Complex.log (z284 + (a : ℂ))).im = -Real.arctan ((33282 / 10000) / (23479 / 1000 + a)) := fun a ha ↦ by
    rw [Complex.log_im, arg_eq_arctan (by simp [hre]; linarith)]
    simp [hre, him, show (-33282 / 10000 : ℝ) / (23479 / 1000 + a) = -((33282 / 10000) / (23479 / 1000 + a)) by ring]
  have harg27 : (Complex.log (27 - z284)).im = Real.arctan ((33282 / 10000) / (27 - 23479 / 1000)) := by
    rw [Complex.log_im, arg_eq_arctan (by simp [hre]; norm_num)]; simp [hre, him]; congr 1; ring
  have him_bd : -π < (dwPot z284).im ∧ (dwPot z284).im ≤ π := by
    have h0 := arctan_bounds (show (0 : ℝ) ≤ (33282 / 10000) / (23479 / 1000) by norm_num)
    have h27 := arctan_bounds (show (0 : ℝ) ≤ (33282 / 10000) / (27 - 23479 / 1000) by norm_num)
    have h37 := arctan_bounds (show (0 : ℝ) ≤ (33282 / 10000) / (23479 / 1000 + 37) by norm_num)
    have h64 := arctan_bounds (show (0 : ℝ) ≤ (33282 / 10000) / (23479 / 1000 + 64) by norm_num)
    have hsum : -2 ≤ (∑ u ∈ Icc (1 : ℕ) 10, (Complex.log (z284 + ((1 + u : ℕ) : ℂ)) - Complex.log (z284 + ((36 - u : ℕ) : ℂ)))).im ∧
        (∑ u ∈ Icc (1 : ℕ) 10, (Complex.log (z284 + ((1 + u : ℕ) : ℂ)) - Complex.log (z284 + ((36 - u : ℕ) : ℂ)))).im ≤ 0 := by
      rw [Complex.im_sum]; constructor
      · calc (-2 : ℝ) = ∑ _u ∈ Icc (1 : ℕ) 10, (-1 / 5 : ℝ) := by norm_num
          _ ≤ _ := sum_le_sum fun u hu ↦ by
            have := mem_Icc.mp hu
            rw [Complex.sub_im, show ((1 + u : ℕ) : ℂ) = (((1 + u : ℕ) : ℝ) : ℂ) by norm_cast,
              show ((36 - u : ℕ) : ℂ) = (((36 - u : ℕ) : ℝ) : ℂ) by norm_cast, harg _ (by positivity), harg _ (by positivity)]
            have h1 := (arctan_bounds (by positivity : (0 : ℝ) ≤ (33282 / 10000) / (23479 / 1000 + ((1 + u : ℕ) : ℝ)))).2
            have h2 := (arctan_bounds (by positivity : (0 : ℝ) ≤ (33282 / 10000) / (23479 / 1000 + ((36 - u : ℕ) : ℝ)))).1
            have h3 : (33282 / 10000 : ℝ) / (23479 / 1000 + ((1 + u : ℕ) : ℝ)) ≤ 1 / 5 := by
              rw [div_le_iff₀ (by positivity)]; linarith [show (2 : ℝ) ≤ ((1 + u : ℕ) : ℝ) by exact_mod_cast (by omega : 2 ≤ 1 + u)]
            have h4 : (0 : ℝ) ≤ ((33282 / 10000 : ℝ) / (23479 / 1000 + ((36 - u : ℕ) : ℝ))) /
                (1 + ((33282 / 10000 : ℝ) / (23479 / 1000 + ((36 - u : ℕ) : ℝ))) ^ 2) := by positivity
            linarith
      · exact sum_nonpos fun u hu ↦ by
          have := mem_Icc.mp hu
          rw [Complex.sub_im, show ((1 + u : ℕ) : ℂ) = (((1 + u : ℕ) : ℝ) : ℂ) by norm_cast,
            show ((36 - u : ℕ) : ℂ) = (((36 - u : ℕ) : ℝ) : ℂ) by norm_cast, harg _ (by positivity), harg _ (by positivity)]
          have hle : (33282 / 10000 : ℝ) / (23479 / 1000 + ((36 - u : ℕ) : ℝ)) ≤ (33282 / 10000) / (23479 / 1000 + ((1 + u : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
              linarith [show ((1 + u : ℕ) : ℝ) ≤ ((36 - u : ℕ) : ℝ) by exact_mod_cast (by omega : 1 + u ≤ 36 - u)])
          linarith [Real.arctan_mono hle]
    have hdw_im : (dwPot z284).im = π + 3 * (Complex.log z284).im - 3 * (Complex.log (27 - z284)).im +
        3 * (Complex.log (z284 + 64)).im - 3 * (Complex.log (z284 + 37)).im +
        (∑ u ∈ Icc (1 : ℕ) 10, (Complex.log (z284 + ((1 + u : ℕ) : ℂ)) - Complex.log (z284 + ((36 - u : ℕ) : ℂ)))).im := by
      unfold dwPot; simp
    have harg0 : (Complex.log z284).im = -Real.arctan ((33282 / 10000) / (23479 / 1000)) := by simpa using harg 0 le_rfl
    have harg64 : (Complex.log (z284 + 64)).im = -Real.arctan ((33282 / 10000) / (23479 / 1000 + 64)) := by simpa using harg 64 (by norm_num)
    have harg37 : (Complex.log (z284 + 37)).im = -Real.arctan ((33282 / 10000) / (23479 / 1000 + 37)) := by simpa using harg 37 (by norm_num)
    rw [hdw_im, harg0, harg27, harg64, harg37]
    constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_four]
  have hlog_eq : dwPot z284 = Complex.log (toC zNumG / toC zDenG) := by
    rw [← exp_dwPot_z284, Complex.log_exp him_bd.1 him_bd.2]
  rw [hlog_eq]
  have hden0 : toC zDenG ≠ 0 := fun h ↦ by
    have := normSq_toC zDenG; rw [h, map_zero] at this
    have : (0 : ℝ) < (gSq zDenG : ℝ) := by exact_mod_cast gauss_cert.1.2
    linarith
  set u : ℂ := toC zNumG / toC zDenG - 1
  have hu : ‖u‖ ≤ 1 / 100000 := by
    have hsub : toC zNumG - toC zDenG = toC (zNumG.1 - zDenG.1, zNumG.2 - zDenG.2) := by unfold toC; push_cast; ring
    have hu_eq : u = toC (zNumG.1 - zDenG.1, zNumG.2 - zDenG.2) / toC zDenG := by simp only [u]; rw [← hsub]; field_simp [hden0]
    rw [hu_eq, norm_div, div_le_iff₀ (norm_pos_iff.mpr hden0)]
    have hsq : ‖toC (zNumG.1 - zDenG.1, zNumG.2 - zDenG.2)‖ ^ 2 * (100000 : ℝ) ^ 2 < ‖toC zDenG‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, normSq_toC, normSq_toC]; exact_mod_cast gauss_cert.1.1
    nlinarith [norm_nonneg (toC (zNumG.1 - zDenG.1, zNumG.2 - zDenG.2)), norm_nonneg (toC zDenG)]
  rw [show toC zNumG / toC zDenG = 1 + u by simp [u]]
  exact (Complex.norm_log_one_add_half_le_self (hu.trans (by norm_num))).trans (by linarith)

lemma exp_wPot_sub_z284 : Complex.exp (wPot z284 - z284 * dwPot z284) = toC wNumG / toC wDenG := by
  have hre : (0 : ℝ) < z284.re := by unfold z284; simp
  have h27 : z284.re < 27 := by unfold z284; simp; norm_num
  have hexp_pow : ∀ (k : ℕ) (c : ℂ), 0 < c.re → Complex.exp ((k : ℂ) * Complex.log c) = c ^ k := fun k c hc ↦ by
    rw [Complex.exp_nat_mul, Complex.exp_log (ne_zero_of_re_pos hc)]
  have hsub : wPot z284 - z284 * dwPot z284 =
      I * (π : ℂ) + (∑ u ∈ Icc (1 : ℕ) 10, (((35 - 2 * u : ℕ) : ℂ) * Complex.log ((35 - 2 * u : ℕ) : ℂ))) -
      162 * Complex.log 27 + 81 * Complex.log (27 - z284) + 192 * Complex.log (z284 + 64) -
      111 * Complex.log (z284 + 37) + ∑ u ∈ Icc (1 : ℕ) 10,
        (((1 + u : ℕ) : ℂ) * Complex.log (z284 + ((1 + u : ℕ) : ℂ)) - ((36 - u : ℕ) : ℂ) * Complex.log (z284 + ((36 - u : ℕ) : ℂ))) := by
    unfold wPot dwPot; simp only [mul_add, mul_sub, Finset.mul_sum]
    have hs : (∑ u ∈ Icc (1 : ℕ) 10, ((z284 + ((1 + u : ℕ) : ℂ)) * Complex.log (z284 + ((1 + u : ℕ) : ℂ)) -
        (z284 + ((36 - u : ℕ) : ℂ)) * Complex.log (z284 + ((36 - u : ℕ) : ℂ)))) -
        (∑ u ∈ Icc (1 : ℕ) 10, (z284 * Complex.log (z284 + ((1 + u : ℕ) : ℂ)) - z284 * Complex.log (z284 + ((36 - u : ℕ) : ℂ)))) =
        ∑ u ∈ Icc (1 : ℕ) 10, (((1 + u : ℕ) : ℂ) * Complex.log (z284 + ((1 + u : ℕ) : ℂ)) -
          ((36 - u : ℕ) : ℂ) * Complex.log (z284 + ((36 - u : ℕ) : ℂ))) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    linear_combination hs
  rw [hsub]; simp only [Complex.exp_add, Complex.exp_sub, Complex.exp_sum]
  have hcprod : (∏ u ∈ Icc (1 : ℕ) 10, Complex.exp (((35 - 2 * u : ℕ) : ℂ) * Complex.log ((35 - 2 * u : ℕ) : ℂ))) =
      ∏ u ∈ Icc (1 : ℕ) 10, ((35 - 2 * u : ℕ) : ℂ) ^ (35 - 2 * u) :=
    prod_congr rfl fun u hu ↦ hexp_pow _ _ (by have := (mem_Icc.mp hu).2; simp; omega)
  have huprod : (∏ u ∈ Icc (1 : ℕ) 10, Complex.exp (((1 + u : ℕ) : ℂ) * Complex.log (z284 + ((1 + u : ℕ) : ℂ))) /
        Complex.exp (((36 - u : ℕ) : ℂ) * Complex.log (z284 + ((36 - u : ℕ) : ℂ)))) =
      (∏ u ∈ Icc (1 : ℕ) 10, (z284 + ((1 + u : ℕ) : ℂ)) ^ (1 + u)) /
      (∏ u ∈ Icc (1 : ℕ) 10, (z284 + ((36 - u : ℕ) : ℂ)) ^ (36 - u)) := by
    rw [← prod_div_distrib]
    exact prod_congr rfl fun u _ ↦ by rw [hexp_pow _ _ (by simp; positivity), hexp_pow _ _ (by simp; positivity)]
  rw [show I * (π : ℂ) = (π : ℂ) * I by ring, Complex.exp_pi_mul_I,
    show (162 : ℂ) = ((162 : ℕ) : ℂ) by norm_num, hexp_pow 162 27 (by norm_num),
    show (81 : ℂ) = ((81 : ℕ) : ℂ) by norm_num, hexp_pow 81 (27 - z284) (by simp; linarith),
    show (192 : ℂ) = ((192 : ℕ) : ℂ) by norm_num, hexp_pow 192 (z284 + 64) (by simp; linarith),
    show (111 : ℂ) = ((111 : ℕ) : ℂ) by norm_num, hexp_pow 111 (z284 + 37) (by simp; linarith),
    hcprod, huprod]
  have hzp : ∀ (a : ℤ) (k : ℕ), toC (234790 + a * 10000, -33282) ^ k = (10000 : ℂ) ^ k * (z284 + (a : ℂ)) ^ k := fun a k ↦ by
    rw [← mul_pow]; congr 1; unfold z284 toC; push_cast; ring
  have hzp_add : ∀ k : ℕ, toC (234790 + (2 + (k : ℤ)) * 10000, -33282) ^ (2 + k) =
      (10000 : ℂ) ^ (2 + k) * (z284 + ((1 + (k + 1) : ℕ) : ℂ)) ^ (1 + (k + 1)) := fun k ↦ by
    rw [show 1 + (k + 1) = 2 + k by omega, ← mul_pow]; congr 1; unfold z284 toC; push_cast; ring
  have hzp_sub : ∀ k : ℕ, k ≤ 9 → toC (234790 + (35 - (k : ℤ)) * 10000, -33282) ^ (35 - k) =
      (10000 : ℂ) ^ (35 - k) * (z284 + ((36 - (k + 1) : ℕ) : ℂ)) ^ (36 - (k + 1)) := fun k hk ↦ by
    rw [show 36 - (k + 1) = 35 - k by omega, ← mul_pow]; congr 1
    rw [Nat.cast_sub (by omega)]; unfold z284 toC; push_cast; ring
  have hz27p : toC (270000 - 234790, 33282) ^ 81 = (10000 : ℂ) ^ 81 * (27 - z284) ^ 81 := by
    rw [← mul_pow]; congr 1; unfold z284 toC; push_cast; ring
  have hnum : toC wNumG = (10000 : ℂ) ^ 416 * ((-1 : ℂ) * (∏ u ∈ Icc (1 : ℕ) 10, ((35 - 2 * u : ℕ) : ℂ) ^ (35 - 2 * u)) *
      (27 - z284) ^ 81 * (z284 + 64) ^ 192 * ∏ u ∈ Icc (1 : ℕ) 10, (z284 + ((1 + u : ℕ) : ℂ)) ^ (1 + u)) := by
    have hcnum : (((List.range 10).foldl (fun acc (k : ℕ) ↦ acc * ((33 - 2 * k : ℕ) : ℤ) ^ (33 - 2 * k)) 1 : ℤ) : ℂ) =
        ∏ u ∈ Icc (1 : ℕ) 10, ((35 - 2 * u : ℕ) : ℂ) ^ (35 - 2 * u) := by
      rw [prod_Icc10, show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
      simp only [List.foldl_cons, List.foldl_nil, Int.cast_mul, Int.cast_pow, Int.cast_natCast, one_mul]
    rw [prod_Icc10 (fun u ↦ (z284 + ((1 + u : ℕ) : ℂ)) ^ (1 + u))]; unfold wNumG
    rw [show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, toC_gMul, toC_gPow]
    have hfront : toC (-((List.range 10).foldl (fun acc (k : ℕ) ↦ acc * ((33 - 2 * k : ℕ) : ℤ) ^ (33 - 2 * k)) 1) * (10000 : ℤ) ^ 78, 0) =
        (-1 : ℂ) * (∏ u ∈ Icc (1 : ℕ) 10, ((35 - 2 * u : ℕ) : ℂ) ^ (35 - 2 * u)) * (10000 : ℂ) ^ 78 := by
      unfold toC; simp only [Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero]
      rw [hcnum]; ring
    rw [show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl] at hfront
    simp only [List.foldl_cons, List.foldl_nil] at hfront
    rw [hfront, hz27p, show (234790 + 640000 : ℤ) = 234790 + 64 * 10000 by decide, hzp 64 192,
      hzp_add 0, hzp_add 1, hzp_add 2, hzp_add 3, hzp_add 4, hzp_add 5, hzp_add 6, hzp_add 7, hzp_add 8, hzp_add 9]
    generalize (10000 : ℂ) = D
    generalize (∏ u ∈ Icc (1 : ℕ) 10, ((35 - 2 * u : ℕ) : ℂ) ^ (35 - 2 * u)) = C0
    generalize (27 - z284) ^ 81 = A0; generalize (z284 + 64) ^ 192 = A1
    generalize (z284 + ((1 + 1 : ℕ) : ℂ)) ^ (1 + 1) = B1; generalize (z284 + ((1 + 2 : ℕ) : ℂ)) ^ (1 + 2) = B2
    generalize (z284 + ((1 + 3 : ℕ) : ℂ)) ^ (1 + 3) = B3; generalize (z284 + ((1 + 4 : ℕ) : ℂ)) ^ (1 + 4) = B4
    generalize (z284 + ((1 + 5 : ℕ) : ℂ)) ^ (1 + 5) = B5; generalize (z284 + ((1 + 6 : ℕ) : ℂ)) ^ (1 + 6) = B6
    generalize (z284 + ((1 + 7 : ℕ) : ℂ)) ^ (1 + 7) = B7; generalize (z284 + ((1 + 8 : ℕ) : ℂ)) ^ (1 + 8) = B8
    generalize (z284 + ((1 + 9 : ℕ) : ℂ)) ^ (1 + 9) = B9; generalize (z284 + ((1 + 10 : ℕ) : ℂ)) ^ (1 + 10) = B10
    have hD : D ^ 78 * D ^ 81 * D ^ 192 * D ^ 2 * D ^ 3 * D ^ 4 * D ^ 5 * D ^ 6 * D ^ 7 * D ^ 8 * D ^ 9 * D ^ 10 * D ^ 11 = D ^ 416 := by
      simp only [← pow_add]
    calc _ = (D ^ 78 * D ^ 81 * D ^ 192 * D ^ 2 * D ^ 3 * D ^ 4 * D ^ 5 * D ^ 6 * D ^ 7 * D ^ 8 * D ^ 9 * D ^ 10 * D ^ 11) *
            ((-1 : ℂ) * C0 * A0 * A1 * (B1 * B2 * B3 * B4 * B5 * B6 * B7 * B8 * B9 * B10)) := by ring
      _ = _ := by rw [hD]
  have hden : toC wDenG = (10000 : ℂ) ^ 416 * ((27 : ℂ) ^ 162 * (z284 + 37) ^ 111 *
      ∏ u ∈ Icc (1 : ℕ) 10, (z284 + ((36 - u : ℕ) : ℂ)) ^ (36 - u)) := by
    rw [prod_Icc10]; unfold wDenG
    rw [show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, toC_gMul, toC_gPow]
    have h27 : toC ((27 : ℤ) ^ 162, 0) = (27 : ℂ) ^ 162 := by
      unfold toC; rw [Int.cast_pow, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero]
    rw [h27, show (234790 + 370000 : ℤ) = 234790 + 37 * 10000 by decide, hzp 37 111,
      hzp_sub 0 (by omega), hzp_sub 1 (by omega), hzp_sub 2 (by omega), hzp_sub 3 (by omega), hzp_sub 4 (by omega),
      hzp_sub 5 (by omega), hzp_sub 6 (by omega), hzp_sub 7 (by omega), hzp_sub 8 (by omega), hzp_sub 9 (by omega)]
    generalize (10000 : ℂ) = D
    generalize (27 : ℂ) ^ 162 = A0; generalize (z284 + 37) ^ 111 = A1
    generalize (z284 + ((36 - 1 : ℕ) : ℂ)) ^ (36 - 1) = B1; generalize (z284 + ((36 - 2 : ℕ) : ℂ)) ^ (36 - 2) = B2
    generalize (z284 + ((36 - 3 : ℕ) : ℂ)) ^ (36 - 3) = B3; generalize (z284 + ((36 - 4 : ℕ) : ℂ)) ^ (36 - 4) = B4
    generalize (z284 + ((36 - 5 : ℕ) : ℂ)) ^ (36 - 5) = B5; generalize (z284 + ((36 - 6 : ℕ) : ℂ)) ^ (36 - 6) = B6
    generalize (z284 + ((36 - 7 : ℕ) : ℂ)) ^ (36 - 7) = B7; generalize (z284 + ((36 - 8 : ℕ) : ℂ)) ^ (36 - 8) = B8
    generalize (z284 + ((36 - 9 : ℕ) : ℂ)) ^ (36 - 9) = B9; generalize (z284 + ((36 - 10 : ℕ) : ℂ)) ^ (36 - 10) = B10
    have hD : D ^ 111 * D ^ 35 * D ^ 34 * D ^ 33 * D ^ 32 * D ^ 31 * D ^ 30 * D ^ 29 * D ^ 28 * D ^ 27 * D ^ 26 = D ^ 416 := by
      simp only [← pow_add]
    calc _ = (D ^ 111 * D ^ 35 * D ^ 34 * D ^ 33 * D ^ 32 * D ^ 31 * D ^ 30 * D ^ 29 * D ^ 28 * D ^ 27 * D ^ 26) *
            (A0 * A1 * (B1 * B2 * B3 * B4 * B5 * B6 * B7 * B8 * B9 * B10)) := by ring
      _ = _ := by rw [hD]
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 416 (by norm_num))]
  simp only [div_eq_mul_inv, mul_inv]; ac_rfl

def ddwTerms : List (ℤ × ℤ × ℤ) :=
  [(3, 234790, -33282), (3, 35210, 33282), (3, 874790, -33282), (-3, 604790, -33282)] ++
  ((List.range 10).flatMap fun k ↦
    [(1, 234790 + (2 + (k : ℤ)) * 10000, -33282), (-1, 234790 + (35 - (k : ℤ)) * 10000, -33282)])

def ddwSumR : ℤ := (ddwTerms.map fun t ↦ (10 ^ 10 * t.1 * t.2.1).ediv (t.2.1 ^ 2 + t.2.2 ^ 2)).sum
def ddwSumI : ℤ := (ddwTerms.map fun t ↦ (-(10 ^ 10 * t.1 * t.2.2)).ediv (t.2.1 ^ 2 + t.2.2 ^ 2)).sum

lemma ddw_cert :
    706000 ≤ ddwSumR ∧ ddwSumR + 24 ≤ 709000 ∧ -384000 ≤ ddwSumI ∧ ddwSumI + 24 ≤ -382000 ∧
    ddwTerms.all (fun t ↦ decide (0 < t.2.1 ^ 2 + t.2.2 ^ 2)) = true ∧ ddwTerms.length = 24 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem exists_saddle :
    ∃ z₀ : ℂ, ‖z₀ - z284‖ ≤ 1 / 1000 ∧ dwPot z₀ = 0 ∧ (wPot z₀).re ≤ -227.4 ∧
      (1 / 4 : ℝ) ≤ |Real.sin (wPot z₀).im| ∧ (1 / 2 : ℝ) ≤ (ddwPot z₀).re ∧ ‖ddwPot z₀‖ ≤ 1 := by
  let A : ℂ := 109 / 100 + (59 / 100) * I
  let s : Set ℂ := Metric.closedBall z284 (1 / 1000)
  let f (z : ℂ) : ℂ := z - A * dwPot z
  have hA : ‖A‖ ≤ 5 / 4 := by
    have : ‖A‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [A]; norm_num
    nlinarith [norm_nonneg A]
  have hs_re : ∀ z ∈ s, (234 / 10 : ℝ) ≤ z.re ∧ z.re ≤ 236 / 10 := fun z hz ↦ by
    have hd : ‖z - z284‖ ≤ 1 / 1000 := by simpa [s, dist_eq_norm] using hz
    have hre := (Complex.abs_re_le_norm _).trans hd
    have hzt : z284.re = 23479 / 1000 := by unfold z284; simp; norm_num
    simp only [Complex.sub_re, hzt] at hre; constructor <;> linarith [(abs_le.mp hre).1, (abs_le.mp hre).2]
  have hd3 : ∀ z ∈ s, ‖dddwPot z‖ ≤ 1 := fun z hz ↦ by
    have hr := hs_re z hz
    have hinv : ∀ (c : ℂ) (r : ℝ), 0 < r → r ≤ c.re → ‖(1 : ℂ) / c ^ 2‖ ≤ 1 / r ^ 2 := fun c r h1 h2 ↦ by
      rw [one_div, norm_inv, norm_pow, ← one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [h2.trans (Complex.re_le_norm c)])
    have hinv3 : ∀ (c : ℂ) (r : ℝ), 0 < r → r ≤ c.re → ‖(3 : ℂ) / c ^ 2‖ ≤ 3 / r ^ 2 := fun c r h1 h2 ↦ by
      rw [show (3 : ℂ) / c ^ 2 = 3 * (1 / c ^ 2) by ring, norm_mul, Complex.norm_ofNat, show (3 : ℝ) / r ^ 2 = 3 * (1 / r ^ 2) by ring]
      linarith [hinv c r h1 h2]
    unfold dddwPot
    have h1 : ‖(-3 : ℂ) / z ^ 2‖ ≤ 3 / 23 ^ 2 := by rw [neg_div, norm_neg]; exact hinv3 z 23 (by norm_num) (by linarith)
    have h2 : ‖(3 : ℂ) / (27 - z) ^ 2‖ ≤ 3 / 3 ^ 2 := hinv3 (27 - z) 3 (by norm_num) (by simp; linarith)
    have h3 : ‖(3 : ℂ) / (z + 64) ^ 2‖ ≤ 3 / 80 ^ 2 := hinv3 (z + 64) 80 (by norm_num) (by simp; linarith)
    have h4 : ‖(3 : ℂ) / (z + 37) ^ 2‖ ≤ 3 / 60 ^ 2 := hinv3 (z + 37) 60 (by norm_num) (by simp; linarith)
    have h5 : ‖∑ u ∈ Icc (1 : ℕ) 10, (-1 / (z + ((1 + u : ℕ) : ℂ)) ^ 2 + 1 / (z + ((36 - u : ℕ) : ℂ)) ^ 2)‖ ≤ 10 * (2 / 20 ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _u ∈ Icc (1 : ℕ) 10, (2 / (20 : ℝ) ^ 2) := sum_le_sum fun u _ ↦ (norm_add_le _ _).trans (by
              rw [neg_div, norm_neg]
              linarith [hinv (z + ((1 + u : ℕ) : ℂ)) 20 (by norm_num) (by simp; linarith [Nat.cast_nonneg (α := ℝ) u]),
                hinv (z + ((36 - u : ℕ) : ℂ)) 20 (by norm_num) (by simp; linarith [Nat.cast_nonneg (α := ℝ) (36 - u)])])
        _ = _ := by norm_num
    have t1 := norm_add_le (-3 / z ^ 2 + 3 / (27 - z) ^ 2 - 3 / (z + 64) ^ 2 + 3 / (z + 37) ^ 2)
      (∑ u ∈ Icc (1 : ℕ) 10, (-1 / (z + ((1 + u : ℕ) : ℂ)) ^ 2 + 1 / (z + ((36 - u : ℕ) : ℂ)) ^ 2))
    have t2 := norm_add_le (-3 / z ^ 2 + 3 / (27 - z) ^ 2 - 3 / (z + 64) ^ 2) (3 / (z + 37) ^ 2)
    have t3 := norm_sub_le (-3 / z ^ 2 + 3 / (27 - z) ^ 2) (3 / (z + 64) ^ 2)
    have t4 := norm_add_le (-3 / z ^ 2) (3 / (27 - z) ^ 2)
    linarith
  have hd2_z284 : (ddwPot z284).re ∈ Set.Icc (706 / 1000 : ℝ) (709 / 1000) ∧
      (ddwPot z284).im ∈ Set.Icc (-384 / 1000 : ℝ) (-382 / 1000) := by
    let termC (t : ℤ × ℤ × ℤ) : ℂ := (t.1 : ℂ) / (((t.2.1 : ℂ) + (t.2.2 : ℂ) * I) / 10000)
    have hterm_re_im : ∀ t : ℤ × ℤ × ℤ, 0 < t.2.1 ^ 2 + t.2.2 ^ 2 →
        let qR := (10 ^ 10 * t.1 * t.2.1).ediv (t.2.1 ^ 2 + t.2.2 ^ 2)
        let qI := (-(10 ^ 10 * t.1 * t.2.2)).ediv (t.2.1 ^ 2 + t.2.2 ^ 2)
        (qR : ℝ) / 10 ^ 6 ≤ (termC t).re ∧ (termC t).re ≤ ((qR : ℝ) + 1) / 10 ^ 6 ∧
        (qI : ℝ) / 10 ^ 6 ≤ (termC t).im ∧ (termC t).im ≤ ((qI : ℝ) + 1) / 10 ^ 6 := fun ⟨c, a, b⟩ hd ↦ by
      set d : ℤ := a ^ 2 + b ^ 2
      have hdp : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have htw : termC (c, a, b) = ((10000 * c : ℝ) : ℂ) / ((a : ℂ) + (b : ℂ) * I) := by
        dsimp only [termC]; rw [div_div_eq_mul_div]; push_cast; ring
      have hns : Complex.normSq ((a : ℂ) + (b : ℂ) * I) = (d : ℝ) := by
        rw [Complex.normSq_apply]; simp [d]; ring
      have hre : (termC (c, a, b)).re = (10000 * (c : ℝ) * (a : ℝ)) / (d : ℝ) := by
        rw [htw, Complex.div_re, hns]; simp
      have him : (termC (c, a, b)).im = (-(10000 * (c : ℝ) * (b : ℝ))) / (d : ℝ) := by
        rw [htw, Complex.div_im, hns]; simp; ring
      have hed : ∀ N : ℤ, ((N.ediv d : ℤ) : ℝ) * (d : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ (((N.ediv d : ℤ) : ℝ) + 1) * (d : ℝ) := fun N ↦ by
        have h1 : N.ediv d * d + N.emod d = N := Int.ediv_mul_add_emod N d
        have h2 : 0 ≤ N.emod d := Int.emod_nonneg N (ne_of_gt hd)
        have h3 : N.emod d < d := Int.emod_lt_of_pos N hd
        constructor <;> exact_mod_cast (by nlinarith : _ ≤ _)
      have hR := hed (10 ^ 10 * c * a)
      have hI := hed (-(10 ^ 10 * c * b))
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat] at hR hI
      dsimp only
      rw [hre, him]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [div_le_div_iff₀ (by positivity) hdp]; linarith [hR.1]
      · rw [div_le_div_iff₀ hdp (by positivity)]; linarith [hR.2]
      · rw [div_le_div_iff₀ (by positivity) hdp]; linarith [hI.1]
      · rw [div_le_div_iff₀ hdp (by positivity)]; linarith [hI.2]
    have hlist : ∀ L : List (ℤ × ℤ × ℤ), (∀ t ∈ L, 0 < t.2.1 ^ 2 + t.2.2 ^ 2) →
        (((L.map fun t ↦ (10 ^ 10 * t.1 * t.2.1).ediv (t.2.1 ^ 2 + t.2.2 ^ 2)).sum : ℤ) : ℝ) / 10 ^ 6 ≤ (L.map termC).sum.re ∧
        (L.map termC).sum.re ≤ ((((L.map fun t ↦ (10 ^ 10 * t.1 * t.2.1).ediv (t.2.1 ^ 2 + t.2.2 ^ 2)).sum : ℤ) : ℝ) + (L.length : ℝ)) / 10 ^ 6 ∧
        (((L.map fun t ↦ (-(10 ^ 10 * t.1 * t.2.2)).ediv (t.2.1 ^ 2 + t.2.2 ^ 2)).sum : ℤ) : ℝ) / 10 ^ 6 ≤ (L.map termC).sum.im ∧
        (L.map termC).sum.im ≤ ((((L.map fun t ↦ (-(10 ^ 10 * t.1 * t.2.2)).ediv (t.2.1 ^ 2 + t.2.2 ^ 2)).sum : ℤ) : ℝ) + (L.length : ℝ)) / 10 ^ 6 := by
      intro L hL
      induction L with
      | nil => simp
      | cons t ts ih =>
        have ht := hterm_re_im t (hL t (List.mem_cons_self ..))
        have hts := ih (fun x hx ↦ hL x (List.mem_cons_of_mem t hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Complex.add_re, Complex.add_im, Int.cast_add, Nat.cast_add, Nat.cast_one]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, hts.1, hts.2.1, hts.2.2.1, hts.2.2.2]
    have hddw_eq : ddwPot z284 = (ddwTerms.map termC).sum := by
      have hz_add : ∀ a : ℤ, z284 + (a : ℂ) = (((234790 + a * 10000 : ℤ) : ℂ) + ((-33282 : ℤ) : ℂ) * I) / 10000 := fun a ↦ by
        unfold z284; push_cast; ring
      have hz0 : z284 = (((234790 : ℤ) : ℂ) + ((-33282 : ℤ) : ℂ) * I) / 10000 := by unfold z284; push_cast; ring
      have hz27 : (27 : ℂ) - z284 = (((35210 : ℤ) : ℂ) + ((33282 : ℤ) : ℂ) * I) / 10000 := by unfold z284; push_cast; ring
      have hddw_val : ddwTerms =
          [(3, 234790, -33282), (3, 35210, 33282), (3, 874790, -33282), (-3, 604790, -33282),
           (1, 254790, -33282), (-1, 584790, -33282), (1, 264790, -33282), (-1, 574790, -33282),
           (1, 274790, -33282), (-1, 564790, -33282), (1, 284790, -33282), (-1, 554790, -33282),
           (1, 294790, -33282), (-1, 544790, -33282), (1, 304790, -33282), (-1, 534790, -33282),
           (1, 314790, -33282), (-1, 524790, -33282), (1, 324790, -33282), (-1, 514790, -33282),
           (1, 334790, -33282), (-1, 504790, -33282), (1, 344790, -33282), (-1, 494790, -33282)] := by decide
      unfold ddwPot
      rw [sum_Icc10, hddw_val]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, termC]
      have hnorm : ∀ k : ℕ, k ≤ 9 →
          z284 + ((1 + (k + 1) : ℕ) : ℂ) = (((234790 + (2 + (k : ℤ)) * 10000 : ℤ) : ℂ) + ((-33282 : ℤ) : ℂ) * I) / 10000 ∧
          z284 + ((36 - (k + 1) : ℕ) : ℂ) = (((234790 + (35 - (k : ℤ)) * 10000 : ℤ) : ℂ) + ((-33282 : ℤ) : ℂ) * I) / 10000 := fun k hk ↦ by
        constructor
        · rw [show ((1 + (k + 1) : ℕ) : ℂ) = ((2 + (k : ℤ) : ℤ) : ℂ) by push_cast; ring]; exact hz_add _
        · rw [show ((36 - (k + 1) : ℕ) : ℂ) = ((35 - (k : ℤ) : ℤ) : ℂ) by
            rw [show 36 - (k + 1) = 35 - k by omega, Nat.cast_sub (by omega)]; push_cast; ring]; exact hz_add _
      rw [hz27,
        show z284 + 64 = z284 + ((64 : ℤ) : ℂ) by norm_num, hz_add 64,
        show z284 + 37 = z284 + ((37 : ℤ) : ℂ) by norm_num, hz_add 37,
        (hnorm 0 (by omega)).1, (hnorm 0 (by omega)).2, (hnorm 1 (by omega)).1, (hnorm 1 (by omega)).2,
        (hnorm 2 (by omega)).1, (hnorm 2 (by omega)).2, (hnorm 3 (by omega)).1, (hnorm 3 (by omega)).2,
        (hnorm 4 (by omega)).1, (hnorm 4 (by omega)).2, (hnorm 5 (by omega)).1, (hnorm 5 (by omega)).2,
        (hnorm 6 (by omega)).1, (hnorm 6 (by omega)).2, (hnorm 7 (by omega)).1, (hnorm 7 (by omega)).2,
        (hnorm 8 (by omega)).1, (hnorm 8 (by omega)).2, (hnorm 9 (by omega)).1, (hnorm 9 (by omega)).2, hz0]
      norm_num [neg_div]; ring
    have hall : ∀ t ∈ ddwTerms, 0 < t.2.1 ^ 2 + t.2.2 ^ 2 := fun t ht ↦
      of_decide_eq_true (List.all_eq_true.mp ddw_cert.2.2.2.2.1 t ht)
    have hb := hlist ddwTerms hall
    rw [hddw_eq]
    have hlen : (ddwTerms.length : ℝ) = 24 := by exact_mod_cast ddw_cert.2.2.2.2.2
    have hc1 : (706000 : ℝ) ≤ (ddwSumR : ℝ) := by exact_mod_cast ddw_cert.1
    have hc2 : (ddwSumR : ℝ) + 24 ≤ 709000 := by exact_mod_cast ddw_cert.2.1
    have hc3 : (-384000 : ℝ) ≤ (ddwSumI : ℝ) := by exact_mod_cast ddw_cert.2.2.1
    have hc4 : (ddwSumI : ℝ) + 24 ≤ -382000 := by exact_mod_cast ddw_cert.2.2.2.1
    change (ddwSumR : ℝ) / 10 ^ 6 ≤ _ ∧ _ ≤ ((ddwSumR : ℝ) + _) / 10 ^ 6 ∧
      (ddwSumI : ℝ) / 10 ^ 6 ≤ _ ∧ _ ≤ ((ddwSumI : ℝ) + _) / 10 ^ 6 at hb
    rw [hlen] at hb
    exact ⟨⟨by linarith [hb.1], by linarith [hb.2.1]⟩, ⟨by linarith [hb.2.2.1], by linarith [hb.2.2.2]⟩⟩
  have h1mA : ‖(1 : ℂ) - A * ddwPot z284‖ ≤ 1 / 100 := by
    have : ‖(1 : ℂ) - A * ddwPot z284‖ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [A, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re, Complex.div_ofNat_re,
        Complex.re_ofNat, Complex.I_re, Complex.div_ofNat_im, Complex.im_ofNat, Complex.I_im,
        Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im]
      nlinarith [hd2_z284.1.1, hd2_z284.1.2, hd2_z284.2.1, hd2_z284.2.2]
    nlinarith [norm_nonneg ((1 : ℂ) - A * ddwPot z284)]
  have hd2_lip : ∀ z ∈ s, ‖ddwPot z - ddwPot z284‖ ≤ ‖z - z284‖ := fun z hz ↦ by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := s) (f := ddwPot) (f' := dddwPot) (C := 1)
      (fun w hw ↦ (hasDerivAt_ddwPot (by linarith [(hs_re w hw).1]) (by linarith [(hs_re w hw).2])).hasDerivWithinAt)
      hd3 (convex_closedBall z284 _) (Metric.mem_closedBall_self (by norm_num)) hz
    simpa using h
  have hf_lip : LipschitzOnWith (1 / 10 : NNReal) f s := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := s) (f := f) (f' := fun z ↦ 1 - A * ddwPot z) (C := 1 / 10)
      (fun w hw ↦ ((hasDerivAt_id' w).fun_sub ((hasDerivAt_dwPot (by linarith [(hs_re w hw).1])
        (by linarith [(hs_re w hw).2])).const_mul A)).hasDerivWithinAt)
      (fun w hw ↦ by
        have hsp : (1 : ℂ) - A * ddwPot w = (1 - A * ddwPot z284) - A * (ddwPot w - ddwPot z284) := by ring
        rw [hsp]
        have hd : ‖w - z284‖ ≤ 1 / 1000 := by simpa [s, dist_eq_norm] using hw
        have h2 : ‖A * (ddwPot w - ddwPot z284)‖ ≤ (5 / 4) * (1 / 1000) := by
          rw [norm_mul]; exact mul_le_mul hA ((hd2_lip w hw).trans hd) (norm_nonneg _) (by norm_num)
        exact (norm_sub_le _ _).trans (by linarith))
      (convex_closedBall z284 _) hy hx
    simpa using h
  have hf_maps : Set.MapsTo f s s := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsp : f z - z284 = (f z - f z284) + (f z284 - z284) := by ring
    rw [hsp]
    have h1 : ‖f z - f z284‖ ≤ (1 / 10 : ℝ) * (1 / 1000) := by
      have hl := hf_lip.dist_le_mul z hz z284 (Metric.mem_closedBall_self (by norm_num))
      simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hl
      have hd : ‖z - z284‖ ≤ 1 / 1000 := by simpa [s, dist_eq_norm] using hz
      linarith
    have h2 : ‖f z284 - z284‖ ≤ (5 / 4) * (2 / 100000) := by
      rw [show f z284 - z284 = -(A * dwPot z284) by simp [f], norm_neg, norm_mul]
      exact mul_le_mul hA norm_dwPot_z284_le (norm_nonneg _) (by norm_num)
    exact (norm_add_le _ _).trans (by linarith)
  let fs : s → s := fun x ↦ ⟨f x.1, hf_maps x.2⟩
  have hcon : ContractingWith (1 / 10 : NNReal) fs := ⟨by norm_num, hf_lip.to_restrict⟩
  have : CompleteSpace s := Metric.isClosed_closedBall.completeSpace_coe
  obtain ⟨⟨z₀, hz₀s⟩, hfix, _, _⟩ := hcon.exists_fixedPoint ⟨z284, Metric.mem_closedBall_self (by norm_num)⟩ (edist_ne_top _ _)
  have hfz0 : f z₀ = z₀ := congrArg Subtype.val hfix
  have hAne : A ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [A] at this
  have hdw0 : dwPot z₀ = 0 := by
    have h : A * dwPot z₀ = 0 := by dsimp only [f] at hfz0; linear_combination -hfz0
    exact (mul_eq_zero.mp h).resolve_left hAne
  have hz₀_dist : ‖z₀ - z284‖ ≤ 1 / 1000 := by simpa [s, dist_eq_norm] using hz₀s
  have hd2_diff : ‖ddwPot z₀ - ddwPot z284‖ ≤ 1 / 1000 := (hd2_lip z₀ hz₀s).trans hz₀_dist
  have hd2_re0 : (1 / 2 : ℝ) ≤ (ddwPot z₀).re := by
    have := (Complex.abs_re_le_norm _).trans hd2_diff; simp at this; linarith [(abs_le.mp this).1, hd2_z284.1.1]
  have hd2_norm0 : ‖ddwPot z₀‖ ≤ 1 := by
    have hsq : ‖ddwPot z284‖ ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [hd2_z284.1.1, hd2_z284.1.2, hd2_z284.2.1, hd2_z284.2.2]
    have h2 : ‖ddwPot z284‖ ≤ 9 / 10 := by nlinarith [norm_nonneg (ddwPot z284)]
    have := norm_sub_norm_le (ddwPot z₀) (ddwPot z284); linarith
  have hdw_s : ∀ z ∈ s, ‖dwPot z‖ ≤ 2 / 1000 := fun z hz ↦ by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := s) (f := dwPot) (f' := ddwPot) (C := 1)
      (fun w hw ↦ (hasDerivAt_dwPot (by linarith [(hs_re w hw).1]) (by linarith [(hs_re w hw).2])).hasDerivWithinAt)
      (fun w hw ↦ by
        have h2 : ‖ddwPot z284‖ ≤ 9 / 10 := by
          have : ‖ddwPot z284‖ ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [hd2_z284.1.1, hd2_z284.1.2, hd2_z284.2.1, hd2_z284.2.2]
          nlinarith [norm_nonneg (ddwPot z284)]
        have := norm_sub_norm_le (ddwPot w) (ddwPot z284)
        have hd : ‖w - z284‖ ≤ 1 / 1000 := by simpa [s, dist_eq_norm] using hw
        linarith [(hd2_lip w hw).trans hd])
      (convex_closedBall z284 _) (Metric.mem_closedBall_self (by norm_num)) hz
    have hd : ‖z - z284‖ ≤ 1 / 1000 := by simpa [s, dist_eq_norm] using hz
    have := norm_sub_norm_le (dwPot z) (dwPot z284); linarith [norm_dwPot_z284_le]
  set W : ℂ := wPot z284 - z284 * dwPot z284
  have hw_diff : ‖wPot z₀ - W‖ ≤ 1 / 100 := by
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := s) (f := wPot) (f' := dwPot) (C := 2 / 1000)
      (fun w hw ↦ (hasDerivAt_wPot (by linarith [(hs_re w hw).1]) (by linarith [(hs_re w hw).2])).hasDerivWithinAt)
      hdw_s (convex_closedBall z284 _) (Metric.mem_closedBall_self (by norm_num)) hz₀s
    have hz_n : ‖z284‖ ≤ 25 := by
      have : ‖z284‖ ^ 2 ≤ 25 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; unfold z284; simp; norm_num
      nlinarith [norm_nonneg z284]
    have h2 : ‖z284 * dwPot z284‖ ≤ 25 * (2 / 100000) := by
      rw [norm_mul]; exact mul_le_mul hz_n norm_dwPot_z284_le (norm_nonneg _) (by norm_num)
    rw [show wPot z₀ - W = (wPot z₀ - wPot z284) + z284 * dwPot z284 by dsimp only [W]; ring]
    exact (norm_add_le _ _).trans (by linarith)
  have hwDen0 : toC wDenG ≠ 0 := fun h ↦ by
    have := normSq_toC wDenG; rw [h, map_zero] at this
    linarith [show (0 : ℝ) < (gSq wDenG : ℝ) by exact_mod_cast gauss_cert.2.1.2]
  have hW_re : W.re ≤ -227.5 := by
    have hnorm : Real.exp W.re = ‖toC wNumG / toC wDenG‖ := by rw [← Complex.norm_exp, exp_wPot_sub_z284]
    have hsq : Real.exp W.re ^ 2 * ((68 : ℝ) * 10 ^ 97) ^ 2 < 1 := by
      rw [hnorm, norm_div, div_pow, div_mul_eq_mul_div, div_lt_one (by rw [Complex.sq_norm, normSq_toC]; exact_mod_cast gauss_cert.2.1.2)]
      rw [Complex.sq_norm, Complex.sq_norm, normSq_toC, normSq_toC]; exact_mod_cast gauss_cert.2.1.1
    have he_lt : Real.exp 1 < 2718281829 / 10 ^ 9 := by
      have h1 := Real.exp_one_lt_d9; linarith
    have he455 : Real.exp 455 < ((68 : ℝ) * 10 ^ 97) ^ 2 := by
      have h1 : Real.exp 455 = (Real.exp 1) ^ 455 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      calc (Real.exp 1) ^ 455 < ((2718281829 : ℝ) / 10 ^ 9) ^ 455 := pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by decide)
        _ < ((68 : ℝ) * 10 ^ 97) ^ 2 := by
          rw [div_pow, ← pow_mul, div_lt_iff₀ (by positivity)]
          have h5 : (((2718281829 : ℕ) ^ 455 : ℕ) : ℝ) < (((10 : ℕ) ^ (9 * 455) * (68 * (10 : ℕ) ^ 97) ^ 2 : ℕ) : ℝ) :=
            Nat.cast_lt.mpr gauss_cert.2.2.1
          simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_comm] using h5
    have h2W : Real.exp (2 * W.re) < Real.exp (-455) := by
      rw [show (2 : ℝ) * W.re = (2 : ℕ) * W.re by norm_num, Real.exp_nat_mul, Real.exp_neg,
        inv_eq_one_div, lt_div_iff₀ (Real.exp_pos 455)]
      exact (mul_lt_mul_of_pos_left he455 (pow_pos (Real.exp_pos W.re) 2)).trans hsq
    linarith [Real.exp_lt_exp.mp h2W]
  have hW_sin : (3 / 10 : ℝ) ≤ |Real.sin W.im| := by
    have hW_ne : toC wNumG / toC wDenG ≠ 0 := by rw [← exp_wPot_sub_z284]; exact Complex.exp_ne_zero _
    have him_eq : Real.sin W.im = (toC wNumG / toC wDenG).im / ‖toC wNumG / toC wDenG‖ := by
      rw [← exp_wPot_sub_z284, Complex.exp_im, Complex.norm_exp, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    have hdiv_im : (toC wNumG / toC wDenG).im = ((gMul wNumG (wDenG.1, -wDenG.2)).2 : ℝ) / (gSq wDenG : ℝ) := by
      rw [Complex.div_im, normSq_toC]; unfold gMul toC; simp; ring
    have hnorm_sq : ‖toC wNumG / toC wDenG‖ ^ 2 = (gSq wNumG : ℝ) / (gSq wDenG : ℝ) := by
      rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, normSq_toC, normSq_toC]
    have hsq : (3 / 10 : ℝ) ^ 2 ≤ (Real.sin W.im) ^ 2 := by
      rw [him_eq, div_pow ((toC wNumG / toC wDenG).im), hdiv_im, hnorm_sq]
      have hdp : (0 : ℝ) < (gSq wDenG : ℝ) := by exact_mod_cast gauss_cert.2.1.2
      have hnp : (0 : ℝ) < (gSq wNumG : ℝ) := by
        rw [← normSq_toC, Complex.normSq_pos]; intro h0; apply hW_ne; rw [h0, zero_div]
      have hrhs : (((gMul wNumG (wDenG.1, -wDenG.2)).2 : ℝ) / (gSq wDenG : ℝ)) ^ 2 / ((gSq wNumG : ℝ) / (gSq wDenG : ℝ)) =
          ((gMul wNumG (wDenG.1, -wDenG.2)).2 : ℝ) ^ 2 / ((gSq wNumG : ℝ) * (gSq wDenG : ℝ)) := by
        field_simp [hdp.ne', hnp.ne']
      rw [hrhs, div_pow, div_le_div_iff₀ (by norm_num) (mul_pos hnp hdp)]
      have h6 : (9 : ℝ) * (gSq wNumG : ℝ) * (gSq wDenG : ℝ) < ((gMul wNumG (wDenG.1, -wDenG.2)).2 : ℝ) ^ 2 * 100 := by
        exact_mod_cast gauss_cert.2.2.2
      linarith
    rw [← sq_abs (Real.sin W.im)] at hsq; nlinarith [abs_nonneg (Real.sin W.im)]
  have hw0_re : (wPot z₀).re ≤ -227.4 := by
    have := (Complex.abs_re_le_norm _).trans hw_diff; simp at this; linarith [(abs_le.mp this).2]
  have hw0_sin : (1 / 4 : ℝ) ≤ |Real.sin (wPot z₀).im| := by
    have him := (Complex.abs_im_le_norm _).trans hw_diff; simp only [Complex.sub_im] at him
    have hlip : |Real.sin (wPot z₀).im - Real.sin W.im| ≤ |(wPot z₀).im - W.im| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (wPot z₀).im W.im
    have := abs_sub_abs_le_abs_sub (Real.sin W.im) (Real.sin (wPot z₀).im)
    rw [abs_sub_comm] at this; linarith
  exact ⟨z₀, hz₀_dist, hdw0, hw0_re, hw0_sin, hd2_re0, hd2_norm0⟩

/- ### Part 5D: Global vertical decay, horizontal Lipschitz, and Stirling rewrite of G_n -/

lemma ddwPot_re_ge {x y : ℝ} (hx1 : 234 / 10 ≤ x) (hx2 : x ≤ 236 / 10) (hy1 : -37 ≤ y) (hy2 : y ≤ 0) :
    (1 / 140 : ℝ) ≤ (ddwPot ((x : ℂ) + (y : ℂ) * I)).re := by
  have hir : ∀ a : ℝ, ((1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)).re = a / (a ^ 2 + y ^ 2) := fun a ↦ by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]; simp; ring
  have hpair : ∀ a b : ℝ, 0 < a → a < b → 37 ^ 2 ≤ a * b →
      0 ≤ ((1 : ℂ) / ((a : ℂ) + (y : ℂ) * I) - 1 / ((b : ℂ) + (y : ℂ) * I)).re := fun a b ha hab hsq ↦ by
    rw [Complex.sub_re, hir, hir, div_sub_div _ _ (by positivity) (by nlinarith)]
    refine div_nonneg ?_ (mul_pos (by positivity) (by nlinarith)).le
    have : a * (b ^ 2 + y ^ 2) - (a ^ 2 + y ^ 2) * b = (b - a) * (a * b - y ^ 2) := by ring
    rw [this]; exact mul_nonneg (by linarith) (by nlinarith)
  have h27 : (1 / 140 : ℝ) ≤ ((3 : ℂ) / (27 - ((x : ℂ) + (y : ℂ) * I))).re := by
    rw [show (27 : ℂ) - ((x : ℂ) + (y : ℂ) * I) = (((27 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) by push_cast; ring,
      div_eq_mul_one_div (3 : ℂ), Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      one_div (((27 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I), Complex.inv_re, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, zero_add, mul_im]
    rw [← mul_div_assoc, le_div_iff₀ (by nlinarith)]; nlinarith
  have h64 : 0 ≤ ((3 : ℂ) / (((x : ℂ) + (y : ℂ) * I) + 64)).re := by
    rw [show ((x : ℂ) + (y : ℂ) * I) + 64 = (((x + 64 : ℝ) : ℂ) + (y : ℂ) * I) by push_cast; ring,
      div_eq_mul_one_div (3 : ℂ), Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, hir]; positivity
  have h037 : 0 ≤ ((3 : ℂ) / ((x : ℂ) + (y : ℂ) * I) - 3 / (((x : ℂ) + (y : ℂ) * I) + 37)).re := by
    rw [show (3 : ℂ) / ((x : ℂ) + (y : ℂ) * I) - 3 / (((x : ℂ) + (y : ℂ) * I) + 37) =
      3 * (1 / ((x : ℂ) + (y : ℂ) * I) - 1 / (((x + 37 : ℝ) : ℂ) + (y : ℂ) * I)) by push_cast; ring,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith [hpair x (x + 37) (by linarith) (by linarith) (by nlinarith)]
  have hsum : 0 ≤ (∑ u ∈ Icc (1 : ℕ) 10, (1 / (((x : ℂ) + (y : ℂ) * I) + ((1 + u : ℕ) : ℂ)) -
      1 / (((x : ℂ) + (y : ℂ) * I) + ((36 - u : ℕ) : ℂ)))).re := by
    rw [Complex.re_sum]
    refine sum_nonneg fun u hu ↦ ?_
    have := mem_Icc.mp hu
    rw [show ((x : ℂ) + (y : ℂ) * I) + ((1 + u : ℕ) : ℂ) = (((x + ((1 + u : ℕ) : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) by push_cast; ring,
      show ((x : ℂ) + (y : ℂ) * I) + ((36 - u : ℕ) : ℂ) = (((x + ((36 - u : ℕ) : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) by push_cast; ring]
    have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast this.1
    have hu10 : (u : ℝ) ≤ 10 := by exact_mod_cast this.2
    have h1u : ((1 + u : ℕ) : ℝ) = 1 + (u : ℝ) := by push_cast; rfl
    have h36u : ((36 - u : ℕ) : ℝ) = 36 - (u : ℝ) := Nat.cast_sub (by omega)
    exact hpair _ _ (by linarith) (by linarith) (by rw [h1u, h36u]; nlinarith)
  have hsp : ddwPot ((x : ℂ) + (y : ℂ) * I) = 3 / (27 - ((x : ℂ) + (y : ℂ) * I)) + 3 / (((x : ℂ) + (y : ℂ) * I) + 64) +
      (3 / ((x : ℂ) + (y : ℂ) * I) - 3 / (((x : ℂ) + (y : ℂ) * I) + 37)) +
      ∑ u ∈ Icc (1 : ℕ) 10, (1 / (((x : ℂ) + (y : ℂ) * I) + ((1 + u : ℕ) : ℂ)) - 1 / (((x : ℂ) + (y : ℂ) * I) + ((36 - u : ℕ) : ℂ))) := by
    unfold ddwPot; ring
  rw [hsp]; simp only [Complex.add_re]; linarith

lemma dwPot_im_le_neg_one {x y : ℝ} (hx1 : 234 / 10 ≤ x) (hx2 : x ≤ 236 / 10) (hy : y ≤ -37) :
    (dwPot ((x : ℂ) + (y : ℂ) * I)).im ≤ -1 := by
  set t : ℝ := -y
  have ht : 37 ≤ t := by linarith
  have harg : ∀ a : ℝ, 0 < a → (Complex.log ((a : ℂ) + (y : ℂ) * I)).im = -Real.arctan (t / a) := fun a ha ↦ by
    rw [Complex.log_im, arg_eq_arctan (by simp [ha])]; simp [t, neg_div]
  have harg27 : (Complex.log (27 - ((x : ℂ) + (y : ℂ) * I))).im = Real.arctan (t / (27 - x)) := by
    rw [Complex.log_im, arg_eq_arctan (by simp; linarith)]; simp [t]
  have hinv : ∀ a : ℝ, 0 < a → Real.arctan (t / a) = π / 2 - Real.arctan (a / t) := fun a ha ↦ by
    have := Real.arctan_inv_of_pos (div_pos ha (by linarith : 0 < t)); simpa [inv_div] using this
  have hsum : (∑ u ∈ Icc (1 : ℕ) 10, (Complex.log (((x : ℂ) + (y : ℂ) * I) + ((1 + u : ℕ) : ℂ)) -
      Complex.log (((x : ℂ) + (y : ℂ) * I) + ((36 - u : ℕ) : ℂ)))).im ≤ 0 := by
    rw [Complex.im_sum]
    refine sum_nonpos fun u hu ↦ ?_
    have := mem_Icc.mp hu
    rw [Complex.sub_im,
      show ((x : ℂ) + (y : ℂ) * I) + ((1 + u : ℕ) : ℂ) = (((x + ((1 + u : ℕ) : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) by push_cast; ring,
      show ((x : ℂ) + (y : ℂ) * I) + ((36 - u : ℕ) : ℂ) = (((x + ((36 - u : ℕ) : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) by push_cast; ring,
      harg _ (by positivity), harg _ (by positivity)]
    have hle : t / (x + ((36 - u : ℕ) : ℝ)) ≤ t / (x + ((1 + u : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by
        linarith [show ((1 + u : ℕ) : ℝ) ≤ ((36 - u : ℕ) : ℝ) by exact_mod_cast (by omega : 1 + u ≤ 36 - u)])
    linarith [Real.arctan_mono hle]
  have him : (dwPot ((x : ℂ) + (y : ℂ) * I)).im = π + 3 * (Complex.log ((x : ℂ) + (y : ℂ) * I)).im -
      3 * (Complex.log (27 - ((x : ℂ) + (y : ℂ) * I))).im +
      3 * (Complex.log (((x + 64 : ℝ) : ℂ) + (y : ℂ) * I)).im -
      3 * (Complex.log (((x + 37 : ℝ) : ℂ) + (y : ℂ) * I)).im +
      (∑ u ∈ Icc (1 : ℕ) 10, (Complex.log (((x : ℂ) + (y : ℂ) * I) + ((1 + u : ℕ) : ℂ)) -
        Complex.log (((x : ℂ) + (y : ℂ) * I) + ((36 - u : ℕ) : ℂ)))).im := by
    unfold dwPot; simp [show ((x : ℂ) + (y : ℂ) * I) + 64 = (((x + 64 : ℝ) : ℂ) + (y : ℂ) * I) by push_cast; ring,
      show ((x : ℂ) + (y : ℂ) * I) + 37 = (((x + 37 : ℝ) : ℂ) + (y : ℂ) * I) by push_cast; ring]
  rw [him, harg x (by linarith), harg27, harg (x + 64) (by linarith), harg (x + 37) (by linarith),
    hinv x (by linarith), hinv (27 - x) (by linarith), hinv (x + 64) (by linarith), hinv (x + 37) (by linarith)]
  have h1 := (arctan_bounds (div_nonneg (by linarith) (by linarith) : 0 ≤ x / t)).2
  have h2 := (arctan_bounds (div_nonneg (by linarith) (by linarith) : 0 ≤ (27 - x) / t)).2
  have h3 := arctan_sub_le (show (x + 37) / t ≤ (x + 64) / t by exact div_le_div_of_nonneg_right (by linarith) (by linarith))
  have h162 : (x / t + (27 - x) / t + ((x + 64) / t - (x + 37) / t)) = 54 / t := by ring
  have h54 : 54 / t ≤ 54 / 37 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
  linarith [Real.pi_gt_three]

lemma wPot_vert_decay {z₀ : ℂ} (hx1 : 234 / 10 ≤ z₀.re) (hx2 : z₀.re ≤ 236 / 10)
    (hy0 : -4 ≤ z₀.im) (hy0' : z₀.im ≤ -2) (hdw0 : dwPot z₀ = 0) {y : ℝ} (hy : y ≤ 0) :
    (wPot ((z₀.re : ℂ) + (y : ℂ) * I) - wPot z₀).re ≤
      if -37 ≤ y then -((y - z₀.im) ^ 2 / 280) else -(|y - z₀.im| / 10) := by
  let x := z₀.re
  let g (t : ℝ) : ℝ := (wPot ((x : ℂ) + (t : ℂ) * I)).re
  let g' (t : ℝ) : ℝ := -(dwPot ((x : ℂ) + (t : ℂ) * I)).im
  have hline : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ (x : ℂ) + (u : ℂ) * I) I t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa using (h1.mul_const I).const_add (x : ℂ)
  have hg1 : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hcomp := (hasDerivAt_wPot (z := (x : ℂ) + (t : ℂ) * I) (by simp [x]; linarith) (by simp [x]; linarith)).scomp t (hline t)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
    simpa [g, g', smul_eq_mul, Function.comp_def] using hre
  have hg2 : ∀ t : ℝ, HasDerivAt g' (-(ddwPot ((x : ℂ) + (t : ℂ) * I)).re) t := fun t ↦ by
    have hcomp := (hasDerivAt_dwPot (z := (x : ℂ) + (t : ℂ) * I) (by simp [x]; linarith) (by simp [x]; linarith)).scomp t (hline t)
    have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcomp).fun_neg
    simpa [g', smul_eq_mul, Function.comp_def] using him
  have hg'0 : g' z₀.im = 0 := by
    dsimp only [g']; rw [show (x : ℂ) + (z₀.im : ℂ) * I = z₀ from Complex.re_add_im z₀, hdw0]; simp
  have hquad : ∀ t ∈ Set.Icc (-37 : ℝ) 0, g t - g z₀.im ≤ -((t - z₀.im) ^ 2 / 280) := fun t ht ↦ by
    have hg'_bd : ∀ u ∈ Set.Icc (-37 : ℝ) 0, (u ≤ z₀.im → (z₀.im - u) / 140 ≤ g' u) ∧ (z₀.im ≤ u → g' u ≤ -(u - z₀.im) / 140) := fun u hu ↦ by
      have hmono : AntitoneOn (fun v ↦ g' v + v / 140) (Set.Icc (-37) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-37) 0)
          (fun v _ ↦ ((hg2 v).fun_add ((hasDerivAt_id' v).div_const 140)).continuousAt.continuousWithinAt)
          (fun v _ ↦ ((hg2 v).fun_add ((hasDerivAt_id' v).div_const 140)).differentiableAt.differentiableWithinAt)
          fun v hv ↦ ?_
        rw [((hg2 v).fun_add ((hasDerivAt_id' v).div_const 140)).deriv]
        have hm := interior_subset hv
        linarith [ddwPot_re_ge hx1 hx2 hm.1 hm.2]
      constructor <;> intro hcmp
      · have := hmono hu ⟨by linarith, by linarith⟩ hcmp; linarith [hg'0]
      · have := hmono ⟨by linarith, by linarith⟩ hu hcmp; linarith [hg'0]
    let φ (u : ℝ) : ℝ := g u + (u - z₀.im) ^ 2 / 280
    have hφd : ∀ u : ℝ, HasDerivAt φ (g' u + (u - z₀.im) / 140) u := fun u ↦ by
      have h1 : HasDerivAt (fun v : ℝ ↦ (v - z₀.im) ^ 2 / 280) ((u - z₀.im) / 140) u := by
        have h := (((hasDerivAt_id' u).sub_const z₀.im).pow 2).div_const 280
        rw [show ((2 : ℕ) : ℝ) * (u - z₀.im) ^ (2 - 1) * 1 / 280 = (u - z₀.im) / 140 by push_cast; ring] at h; exact h
      exact (hg1 u).fun_add h1
    rcases le_total t z₀.im with hle | hle
    · have hinc : MonotoneOn φ (Set.Icc t z₀.im) := monotoneOn_of_deriv_nonneg (convex_Icc t z₀.im)
        (fun u _ ↦ (hφd u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hφd u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
          rw [(hφd u).deriv]; have hm := interior_subset hu
          linarith [(hg'_bd u ⟨by linarith [ht.1, hm.1], by linarith [hm.2]⟩).1 hm.2]
      have := hinc (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle; simp only [φ, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at this; linarith
    · have hdec : AntitoneOn φ (Set.Icc z₀.im t) := antitoneOn_of_deriv_nonpos (convex_Icc z₀.im t)
        (fun u _ ↦ (hφd u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hφd u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
          rw [(hφd u).deriv]; have hm := interior_subset hu
          linarith [(hg'_bd u ⟨by linarith [hm.1], by linarith [ht.2, hm.2]⟩).2 hm.1]
      have := hdec (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle; simp only [φ, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at this; linarith
  have hgoal_eq : (wPot ((x : ℂ) + (y : ℂ) * I) - wPot z₀).re = g y - g z₀.im := by
    simp [g, x, Complex.re_add_im z₀]
  rw [hgoal_eq]
  split_ifs with hy37
  · exact hquad y ⟨hy37, hy⟩
  · push Not at hy37
    have h37 := hquad (-37) ⟨le_rfl, by norm_num⟩
    have hinc : MonotoneOn (fun u ↦ g u - u) (Set.Icc y (-37)) := monotoneOn_of_deriv_nonneg (convex_Icc y (-37))
      (fun u _ ↦ ((hg1 u).fun_sub (hasDerivAt_id' u)).continuousAt.continuousWithinAt)
      (fun u _ ↦ ((hg1 u).fun_sub (hasDerivAt_id' u)).differentiableAt.differentiableWithinAt) fun u hu ↦ by
        rw [((hg1 u).fun_sub (hasDerivAt_id' u)).deriv]
        have := dwPot_im_le_neg_one hx1 hx2 (interior_subset hu).2
        dsimp only [g']; linarith
    have hstep := hinc (Set.left_mem_Icc.mpr hy37.le) (Set.right_mem_Icc.mpr hy37.le) hy37.le
    rw [abs_of_neg (by linarith)]; nlinarith

lemma wPot_horiz_lip {x₁ x₂ y : ℝ} (h1 : 234 / 10 ≤ x₁) (h2 : x₁ ≤ 236 / 10)
    (h3 : 234 / 10 ≤ x₂) (h4 : x₂ ≤ 236 / 10) :
    |(wPot ((x₁ : ℂ) + (y : ℂ) * I) - wPot ((x₂ : ℂ) + (y : ℂ) * I)).re| ≤ 120 * |x₁ - x₂| := by
  have hrat : ∀ a b : ℝ, 0 < a → a ≤ b → |Real.log ‖(b : ℂ) + (y : ℂ) * I‖ - Real.log ‖(a : ℂ) + (y : ℂ) * I‖| ≤ b / a := fun a b ha hab ↦ by
    have hna : 0 < ‖(a : ℂ) + (y : ℂ) * I‖ := norm_pos_iff.mpr (ne_zero_of_re_pos (by simp [ha]))
    have hnb : 0 < ‖(b : ℂ) + (y : ℂ) * I‖ := norm_pos_iff.mpr (ne_zero_of_re_pos (by simp; linarith))
    have hsq1 : ‖(a : ℂ) + (y : ℂ) * I‖ ^ 2 ≤ ‖(b : ℂ) + (y : ℂ) * I‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have hsq2 : ‖(b : ℂ) + (y : ℂ) * I‖ ^ 2 ≤ (b / a) ^ 2 * ‖(a : ℂ) + (y : ℂ) * I‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply]; simp
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : (b * b + y * y) * a ^ 2 ≤ b ^ 2 * (a * a + y * y) ↔ y ^ 2 * a ^ 2 ≤ y ^ 2 * b ^ 2 := by
        constructor <;> intro h <;> nlinarith
      rw [this]; exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg y)
    have hle1 : ‖(a : ℂ) + (y : ℂ) * I‖ ≤ ‖(b : ℂ) + (y : ℂ) * I‖ := by nlinarith
    have hle2 : ‖(b : ℂ) + (y : ℂ) * I‖ ≤ (b / a) * ‖(a : ℂ) + (y : ℂ) * I‖ := by
      have hba : 0 < b / a := div_pos (by linarith) ha
      have hprod : 0 ≤ (b / a) * ‖(a : ℂ) + (y : ℂ) * I‖ := mul_nonneg hba.le hna.le
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hna hle1)), ← Real.log_div hnb.ne' hna.ne']
    exact (Real.log_le_log (div_pos hnb hna) ((div_le_iff₀ hna).mpr hle2)).trans ((Real.log_le_sub_one_of_pos (div_pos (by linarith) ha)).trans (by linarith))
  have hd_bd : ∀ x ∈ Set.Icc (234 / 10 : ℝ) (236 / 10), |(dwPot ((x : ℂ) + (y : ℂ) * I)).re| ≤ 120 := fun x hx ↦ by
    have hre : (dwPot ((x : ℂ) + (y : ℂ) * I)).re =
        3 * (Real.log ‖(x : ℂ) + (y : ℂ) * I‖ - Real.log ‖((27 - x : ℝ) : ℂ) + (y : ℂ) * I‖) +
        3 * (Real.log ‖((x + 64 : ℝ) : ℂ) + (y : ℂ) * I‖ - Real.log ‖((x + 37 : ℝ) : ℂ) + (y : ℂ) * I‖) +
        ∑ u ∈ Icc (1 : ℕ) 10, (Real.log ‖((x + ((1 + u : ℕ) : ℝ) : ℝ) : ℂ) + (y : ℂ) * I‖ -
          Real.log ‖((x + ((36 - u : ℕ) : ℝ) : ℝ) : ℂ) + (y : ℂ) * I‖) := by
      unfold dwPot; simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
        Complex.I_im, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.log_re, Complex.re_sum,
        zero_mul, mul_zero, sub_zero, zero_add]
      have h27n : ‖(27 : ℂ) - ((x : ℂ) + (y : ℂ) * I)‖ = ‖((27 - x : ℝ) : ℂ) + (y : ℂ) * I‖ := by
        have : ‖(27 : ℂ) - ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 = ‖((27 - x : ℝ) : ℂ) + (y : ℂ) * I‖ ^ 2 := by
          simp only [Complex.sq_norm, Complex.normSq_apply]; simp
        nlinarith [norm_nonneg ((27 : ℂ) - ((x : ℂ) + (y : ℂ) * I)), norm_nonneg (((27 - x : ℝ) : ℂ) + (y : ℂ) * I)]
      rw [h27n, show ((x : ℂ) + (y : ℂ) * I) + 64 = (((x + 64 : ℝ) : ℂ) + (y : ℂ) * I) by push_cast; ring,
        show ((x : ℂ) + (y : ℂ) * I) + 37 = (((x + 37 : ℝ) : ℂ) + (y : ℂ) * I) by push_cast; ring]
      have hs : ∑ u ∈ Icc (1 : ℕ) 10, (Real.log ‖((x : ℂ) + (y : ℂ) * I) + ((1 + u : ℕ) : ℂ)‖ -
            Real.log ‖((x : ℂ) + (y : ℂ) * I) + ((36 - u : ℕ) : ℂ)‖) =
          ∑ u ∈ Icc (1 : ℕ) 10, (Real.log ‖((x + ((1 + u : ℕ) : ℝ) : ℝ) : ℂ) + (y : ℂ) * I‖ -
            Real.log ‖((x + ((36 - u : ℕ) : ℝ) : ℝ) : ℂ) + (y : ℂ) * I‖) :=
        sum_congr rfl fun u _ ↦ by
          rw [show ((x : ℂ) + (y : ℂ) * I) + ((1 + u : ℕ) : ℂ) = (((x + ((1 + u : ℕ) : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) by push_cast; ring,
            show ((x : ℂ) + (y : ℂ) * I) + ((36 - u : ℕ) : ℂ) = (((x + ((36 - u : ℕ) : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) by push_cast; ring]
      rw [hs]; ring
    rw [hre]
    have b1 := (hrat (27 - x) x (by linarith [hx.2]) (by linarith [hx.1])).trans (by rw [div_le_iff₀ (by linarith [hx.2])]; linarith [hx.1, hx.2] : x / (27 - x) ≤ 8)
    have b2 := (hrat (x + 37) (x + 64) (by linarith [hx.1]) (by linarith)).trans (by rw [div_le_iff₀ (by linarith [hx.1])]; linarith [hx.1] : (x + 64) / (x + 37) ≤ 2)
    have b3 : |∑ u ∈ Icc (1 : ℕ) 10, (Real.log ‖((x + ((1 + u : ℕ) : ℝ) : ℝ) : ℂ) + (y : ℂ) * I‖ -
        Real.log ‖((x + ((36 - u : ℕ) : ℝ) : ℝ) : ℂ) + (y : ℂ) * I‖)| ≤ 10 * 3 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _u ∈ Icc (1 : ℕ) 10, (3 : ℝ) := sum_le_sum fun u hu ↦ by
              have := mem_Icc.mp hu; rw [abs_sub_comm]
              have hpos1 : 0 < x + ((1 + u : ℕ) : ℝ) := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) (1 + u)]
              refine (hrat _ _ hpos1 (by
                linarith [show ((1 + u : ℕ) : ℝ) ≤ ((36 - u : ℕ) : ℝ) by exact_mod_cast (by omega : 1 + u ≤ 36 - u)])).trans ?_
              rw [div_le_iff₀ hpos1]
              linarith [hx.1, show ((36 - u : ℕ) : ℝ) ≤ 35 by exact_mod_cast (by omega : 36 - u ≤ 35),
                show (2 : ℝ) ≤ ((1 + u : ℕ) : ℝ) by exact_mod_cast (by omega : 2 ≤ 1 + u)]
        _ = _ := by norm_num
    have := abs_add_le (3 * (Real.log ‖(x : ℂ) + (y : ℂ) * I‖ - Real.log ‖((27 - x : ℝ) : ℂ) + (y : ℂ) * I‖) +
        3 * (Real.log ‖((x + 64 : ℝ) : ℂ) + (y : ℂ) * I‖ - Real.log ‖((x + 37 : ℝ) : ℂ) + (y : ℂ) * I‖))
      (∑ u ∈ Icc (1 : ℕ) 10, (Real.log ‖((x + ((1 + u : ℕ) : ℝ) : ℝ) : ℂ) + (y : ℂ) * I‖ -
        Real.log ‖((x + ((36 - u : ℕ) : ℝ) : ℝ) : ℂ) + (y : ℂ) * I‖))
    have := abs_add_le (3 * (Real.log ‖(x : ℂ) + (y : ℂ) * I‖ - Real.log ‖((27 - x : ℝ) : ℂ) + (y : ℂ) * I‖))
      (3 * (Real.log ‖((x + 64 : ℝ) : ℂ) + (y : ℂ) * I‖ - Real.log ‖((x + 37 : ℝ) : ℂ) + (y : ℂ) * I‖))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at *
    linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (234 / 10 : ℝ) (236 / 10)) (f := fun x : ℝ ↦ (wPot ((x : ℂ) + (y : ℂ) * I)).re)
    (f' := fun x : ℝ ↦ (dwPot ((x : ℂ) + (y : ℂ) * I)).re) (C := 120)
    (fun x hx ↦ by
      have hl : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + (y : ℂ) * I) 1 x := by
        simpa using Complex.ofRealCLM.hasDerivAt.add_const ((y : ℂ) * I)
      have hc := (hasDerivAt_wPot (z := (x : ℂ) + (y : ℂ) * I) (by simp; linarith [hx.1]) (by simp; linarith [hx.2])).scomp x hl
      simpa [smul_eq_mul, Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc).hasDerivWithinAt)
    (fun x hx ↦ by simpa [Real.norm_eq_abs] using hd_bd x hx)
    (convex_Icc _ _) ⟨h3, h4⟩ ⟨h1, h2⟩
  simpa [Real.norm_eq_abs, Complex.sub_re] using hmvt

noncomputable def pref (ζ : ℂ) : ℂ :=
  ((2 * π : ℝ) : ℂ) ^ 5 * (∏ u ∈ Icc (1 : ℕ) 10, ((Real.sqrt ((35 - 2 * u : ℕ) : ℝ) : ℝ) : ℂ)) / (2 * 27 ^ 3) *
    (37 + 2 * ζ) * Complex.exp (-(3 / 2 : ℂ) * Complex.log ζ + (3 / 2 : ℂ) * Complex.log (27 - ζ) +
      (3 / 2 : ℂ) * Complex.log (ζ + 64) - (3 / 2 : ℂ) * Complex.log (ζ + 37) -
      (1 / 2 : ℂ) * ∑ u ∈ Icc (1 : ℕ) 10, (Complex.log (ζ + ((1 + u : ℕ) : ℂ)) + Complex.log (ζ + ((36 - u : ℕ) : ℂ))))

noncomputable def remTot (n : ℕ) (ζ : ℂ) : ℂ :=
  (∑ u ∈ Icc (1 : ℕ) 10, stirRem (((35 - 2 * u) * n : ℕ) : ℂ)) - 6 * stirRem ((27 * n : ℕ) : ℂ) +
    3 * stirRem ((n : ℂ) * ζ) + 3 * stirRem ((n : ℂ) * (27 - ζ)) + 3 * stirRem ((n : ℂ) * (ζ + 64)) -
    3 * stirRem ((n : ℂ) * (ζ + 37)) + ∑ u ∈ Icc (1 : ℕ) 10, (stirRem ((n : ℂ) * (ζ + ((1 + u : ℕ) : ℂ))) -
      stirRem ((n : ℂ) * (ζ + ((36 - u : ℕ) : ℂ))))

lemma G_n_stirling {n : ℕ} {ζ : ℂ} (hn : 1 ≤ n) (h1 : 234 / 10 ≤ ζ.re) (h2 : ζ.re ≤ 236 / 10) :
    G_n n ((n : ℂ) * ζ) = ((n : ℂ) ^ 7)⁻¹ * pref ζ * (1 + Complex.exp (-2 * I * (π : ℂ) * (n : ℂ) * ζ)) *
      Complex.exp ((n : ℂ) * wPot ζ + remTot n ζ) := by
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq_ne : ((Real.sqrt (2 * π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hsq2 : ((Real.sqrt (2 * π) : ℝ) : ℂ) ^ 2 = ((2 * π : ℝ) : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
  have hG : ∀ c : ℂ, 2 ≤ c.re → Complex.Gamma ((n : ℂ) * c) = ((Real.sqrt (2 * π) : ℝ) : ℂ) *
      Complex.exp (((n : ℂ) * c - 1 / 2) * Complex.log (n : ℂ) + ((n : ℂ) * c - 1 / 2) * Complex.log c -
        (n : ℂ) * c + stirRem ((n : ℂ) * c)) := fun c hc ↦ by
    have hcr : 0 < ((n : ℂ) * c).re := by simp [mul_pos hnp (by linarith : 0 < c.re)]
    have hcn : 2 ≤ ‖(n : ℂ) * c‖ := by
      calc (2 : ℝ) ≤ (n : ℝ) * c.re := by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
        _ = ((n : ℂ) * c).re := by simp
        _ ≤ _ := Complex.re_le_norm _
    rw [Gamma_stirling hcr hcn, log_mul_re_pos (by simp [hnp]) (by linarith)]; congr 2; ring
  have hG1 : ∀ c : ℂ, 2 ≤ c.re → Complex.Gamma ((n : ℂ) * c + 1) = ((Real.sqrt (2 * π) : ℝ) : ℂ) *
      Complex.exp (((n : ℂ) * c + 1 / 2) * Complex.log (n : ℂ) + ((n : ℂ) * c + 1 / 2) * Complex.log c -
        (n : ℂ) * c + stirRem ((n : ℂ) * c)) := fun c hc ↦ by
    have hcr : 0 < ((n : ℂ) * c).re := by simp [mul_pos hnp (by linarith : 0 < c.re)]
    have hcn : 2 ≤ ‖(n : ℂ) * c‖ := by
      calc (2 : ℝ) ≤ (n : ℝ) * c.re := by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
        _ = ((n : ℂ) * c).re := by simp
        _ ≤ _ := Complex.re_le_norm _
    rw [Gamma_stirling_add_one hcr hcn, log_mul_re_pos (by simp [hnp]) (by linarith)]; congr 2; ring
  have hFac : ∀ k : ℕ, 2 ≤ k → (((k * n).factorial : ℕ) : ℂ) = ((Real.sqrt (2 * π) : ℝ) : ℂ) *
      ((Real.sqrt (k : ℝ) : ℝ) : ℂ) * Complex.exp ((((k : ℂ) * (n : ℂ) + 1 / 2) * Complex.log (n : ℂ) +
        (k : ℂ) * (n : ℂ) * Complex.log (k : ℂ) - (k : ℂ) * (n : ℂ) + stirRem ((k * n : ℕ) : ℂ))) := fun k hk ↦ by
    have hkp : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    rw [factorial_stirling (by nlinarith : 2 ≤ k * n), Nat.cast_mul, log_mul_re_pos (by simp [hkp]) (by simp [hnp])]
    have hsk : ((Real.sqrt (k : ℝ) : ℝ) : ℂ) = Complex.exp ((1 / 2 : ℂ) * Complex.log (k : ℂ)) := by
      rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_log hkp.le,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_mul, ← ofReal_exp,
        Real.sqrt_eq_rpow, Real.rpow_def_of_pos hkp]; congr 2; ring
    rw [mul_assoc, hsk, ← Complex.exp_add]; congr 2; ring
  have hsum35 : ∑ u ∈ Icc (1 : ℕ) 10, ((35 - 2 * u : ℕ) : ℂ) = 240 := by
    exact_mod_cast (by decide : ∑ u ∈ Icc (1 : ℕ) 10, (35 - 2 * u) = 240)
  have hC_eq : (C_n n : ℂ) = ((2 * π : ℝ) : ℂ) ^ 2 *
      (∏ u ∈ Icc (1 : ℕ) 10, ((Real.sqrt ((35 - 2 * u : ℕ) : ℝ) : ℝ) : ℂ)) / 27 ^ 3 *
      Complex.exp ((78 * (n : ℂ) + 2) * Complex.log (n : ℂ) +
        (n : ℂ) * ((∑ u ∈ Icc (1 : ℕ) 10, ((35 - 2 * u : ℕ) : ℂ) * Complex.log ((35 - 2 * u : ℕ) : ℂ)) - 162 * Complex.log 27) -
        78 * (n : ℂ) + (∑ u ∈ Icc (1 : ℕ) 10, stirRem (((35 - 2 * u) * n : ℕ) : ℂ)) - 6 * stirRem ((27 * n : ℕ) : ℂ)) := by
    rw [C_n, Rat.cast_div, Rat.cast_prod, Rat.cast_pow]
    simp only [Rat.cast_natCast]
    rw [prod_congr rfl fun u hu ↦ hFac (35 - 2 * u) (by have := (mem_Icc.mp hu).2; omega), hFac 27 (by decide),
      prod_mul_distrib, prod_mul_distrib, prod_const, Nat.card_Icc, show 10 + 1 - 1 = 10 by decide,
      ← Complex.exp_sum, mul_pow, mul_pow, ← Complex.exp_nat_mul]
    have hsq27 : ((Real.sqrt (27 : ℝ) : ℝ) : ℂ) ^ 6 = 27 ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, ← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hp4 : ((Real.sqrt (2 * π) : ℝ) : ℂ) ^ 10 / ((Real.sqrt (2 * π) : ℝ) : ℂ) ^ 6 = ((2 * π : ℝ) : ℂ) ^ 2 := by
      rw [show (10 : ℕ) = 4 + 6 by decide, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero 6 hsq_ne),
        show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq2]
    have hexp_s : (∑ u ∈ Icc (1 : ℕ) 10, ((((35 - 2 * u : ℕ) : ℂ) * (n : ℂ) + 1 / 2) * Complex.log (n : ℂ) +
          ((35 - 2 * u : ℕ) : ℂ) * (n : ℂ) * Complex.log ((35 - 2 * u : ℕ) : ℂ) -
          ((35 - 2 * u : ℕ) : ℂ) * (n : ℂ) + stirRem (((35 - 2 * u) * n : ℕ) : ℂ))) -
        (6 : ℕ) * (((27 : ℂ) * (n : ℂ) + 1 / 2) * Complex.log (n : ℂ) + 27 * (n : ℂ) * Complex.log 27 -
          27 * (n : ℂ) + stirRem ((27 * n : ℕ) : ℂ)) =
        (78 * (n : ℂ) + 2) * Complex.log (n : ℂ) +
          (n : ℂ) * ((∑ u ∈ Icc (1 : ℕ) 10, ((35 - 2 * u : ℕ) : ℂ) * Complex.log ((35 - 2 * u : ℕ) : ℂ)) - 162 * Complex.log 27) -
          78 * (n : ℂ) + (∑ u ∈ Icc (1 : ℕ) 10, stirRem (((35 - 2 * u) * n : ℕ) : ℂ)) - 6 * stirRem ((27 * n : ℕ) : ℂ) := by
      simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, Nat.card_Icc,
        show 10 + 1 - 1 = 10 by decide, nsmul_eq_mul, hsum35]
      have hrw : ∑ u ∈ Icc (1 : ℕ) 10, ((35 - 2 * u : ℕ) : ℂ) * (n : ℂ) * Complex.log ((35 - 2 * u : ℕ) : ℂ) =
          (n : ℂ) * ∑ u ∈ Icc (1 : ℕ) 10, (((35 - 2 * u : ℕ) : ℂ) * Complex.log ((35 - 2 * u : ℕ) : ℂ)) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      rw [hrw]; push_cast; ring
    rw [← hexp_s, Complex.exp_sub, Nat.cast_ofNat, hsq27, ← hp4]; simp only [div_eq_mul_inv, mul_inv]; ac_rfl
  have hP1 : Complex.Gamma ((n : ℂ) * ζ) ^ 3 * Complex.Gamma (((27 * n + 1 : ℕ) : ℂ) - (n : ℂ) * ζ) ^ 3 *
      (Complex.Gamma ((n : ℂ) * ζ + ((64 * n + 1 : ℕ) : ℂ)) / Complex.Gamma ((n : ℂ) * ζ + ((37 * n + 1 : ℕ) : ℂ))) ^ 3 =
      ((2 * π : ℝ) : ℂ) ^ 3 * Complex.exp (162 * (n : ℂ) * Complex.log (n : ℂ) +
        (n : ℂ) * (3 * ζ * Complex.log ζ + 3 * (27 - ζ) * Complex.log (27 - ζ) + 3 * (ζ + 64) * Complex.log (ζ + 64) -
          3 * (ζ + 37) * Complex.log (ζ + 37)) + (-(3 / 2 : ℂ) * Complex.log ζ + (3 / 2 : ℂ) * Complex.log (27 - ζ) +
          (3 / 2 : ℂ) * Complex.log (ζ + 64) - (3 / 2 : ℂ) * Complex.log (ζ + 37)) - 162 * (n : ℂ) +
        3 * stirRem ((n : ℂ) * ζ) + 3 * stirRem ((n : ℂ) * (27 - ζ)) + 3 * stirRem ((n : ℂ) * (ζ + 64)) - 3 * stirRem ((n : ℂ) * (ζ + 37))) := by
    rw [show (((27 * n + 1 : ℕ) : ℂ) - (n : ℂ) * ζ) = (n : ℂ) * (27 - ζ) + 1 by push_cast; ring,
      show ((n : ℂ) * ζ + ((64 * n + 1 : ℕ) : ℂ)) = (n : ℂ) * (ζ + 64) + 1 by push_cast; ring,
      show ((n : ℂ) * ζ + ((37 * n + 1 : ℕ) : ℂ)) = (n : ℂ) * (ζ + 37) + 1 by push_cast; ring,
      hG ζ (by linarith), hG1 (27 - ζ) (by simp; linarith), hG1 (ζ + 64) (by simp; linarith), hG1 (ζ + 37) (by simp; linarith),
      mul_div_mul_left _ _ hsq_ne, ← Complex.exp_sub, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hp6 : ((Real.sqrt (2 * π) : ℝ) : ℂ) ^ 3 * ((Real.sqrt (2 * π) : ℝ) : ℂ) ^ 3 = ((2 * π : ℝ) : ℂ) ^ 3 := by
      rw [← pow_add, show (3 + 3 : ℕ) = 2 * 3 by decide, pow_mul, hsq2]
    set A1 := (3 : ℕ) * (((n : ℂ) * ζ - 1 / 2) * Complex.log (n : ℂ) + ((n : ℂ) * ζ - 1 / 2) * Complex.log ζ - (n : ℂ) * ζ + stirRem ((n : ℂ) * ζ))
    set A2 := (3 : ℕ) * (((n : ℂ) * (27 - ζ) + 1 / 2) * Complex.log (n : ℂ) + ((n : ℂ) * (27 - ζ) + 1 / 2) * Complex.log (27 - ζ) - (n : ℂ) * (27 - ζ) + stirRem ((n : ℂ) * (27 - ζ)))
    set A3 := (3 : ℕ) * ((((n : ℂ) * (ζ + 64) + 1 / 2) * Complex.log (n : ℂ) + ((n : ℂ) * (ζ + 64) + 1 / 2) * Complex.log (ζ + 64) - (n : ℂ) * (ζ + 64) + stirRem ((n : ℂ) * (ζ + 64))) -
      (((n : ℂ) * (ζ + 37) + 1 / 2) * Complex.log (n : ℂ) + ((n : ℂ) * (ζ + 37) + 1 / 2) * Complex.log (ζ + 37) - (n : ℂ) * (ζ + 37) + stirRem ((n : ℂ) * (ζ + 37))))
    calc (((Real.sqrt (2 * π) : ℝ) : ℂ) ^ 3 * Complex.exp A1) * (((Real.sqrt (2 * π) : ℝ) : ℂ) ^ 3 * Complex.exp A2) * Complex.exp A3
        = (((Real.sqrt (2 * π) : ℝ) : ℂ) ^ 3 * ((Real.sqrt (2 * π) : ℝ) : ℂ) ^ 3) * (Complex.exp A1 * Complex.exp A2 * Complex.exp A3) := by ring
      _ = _ := by rw [hp6, ← Complex.exp_add, ← Complex.exp_add]; congr 2; dsimp only [A1, A2, A3]; push_cast; ring
  have hP2 : (∏ u ∈ Icc (1 : ℕ) 10, (Complex.Gamma ((n : ℂ) * ζ + (((1 + u) * n : ℕ) : ℂ)) /
        Complex.Gamma ((n : ℂ) * ζ + (((36 - u) * n + 1 : ℕ) : ℂ)))) =
      Complex.exp ((-240 * (n : ℂ) - 10) * Complex.log (n : ℂ) +
        (n : ℂ) * (∑ u ∈ Icc (1 : ℕ) 10, ((ζ + ((1 + u : ℕ) : ℂ)) * Complex.log (ζ + ((1 + u : ℕ) : ℂ)) -
          (ζ + ((36 - u : ℕ) : ℂ)) * Complex.log (ζ + ((36 - u : ℕ) : ℂ)))) -
        (1 / 2 : ℂ) * (∑ u ∈ Icc (1 : ℕ) 10, (Complex.log (ζ + ((1 + u : ℕ) : ℂ)) + Complex.log (ζ + ((36 - u : ℕ) : ℂ)))) +
        240 * (n : ℂ) + ∑ u ∈ Icc (1 : ℕ) 10, (stirRem ((n : ℂ) * (ζ + ((1 + u : ℕ) : ℂ))) - stirRem ((n : ℂ) * (ζ + ((36 - u : ℕ) : ℂ))))) := by
    have hc : ∀ u ∈ Icc (1 : ℕ) 10, Complex.Gamma ((n : ℂ) * ζ + (((1 + u) * n : ℕ) : ℂ)) /
        Complex.Gamma ((n : ℂ) * ζ + (((36 - u) * n + 1 : ℕ) : ℂ)) =
        Complex.exp ((-((35 - 2 * u : ℕ) : ℂ) * (n : ℂ) - 1) * Complex.log (n : ℂ) +
          (n : ℂ) * ((ζ + ((1 + u : ℕ) : ℂ)) * Complex.log (ζ + ((1 + u : ℕ) : ℂ)) -
            (ζ + ((36 - u : ℕ) : ℂ)) * Complex.log (ζ + ((36 - u : ℕ) : ℂ))) -
          (1 / 2 : ℂ) * (Complex.log (ζ + ((1 + u : ℕ) : ℂ)) + Complex.log (ζ + ((36 - u : ℕ) : ℂ))) +
          ((35 - 2 * u : ℕ) : ℂ) * (n : ℂ) + (stirRem ((n : ℂ) * (ζ + ((1 + u : ℕ) : ℂ))) - stirRem ((n : ℂ) * (ζ + ((36 - u : ℕ) : ℂ))))) := fun u hu ↦ by
      have hu10 := (mem_Icc.mp hu).2
      rw [show (n : ℂ) * ζ + (((1 + u) * n : ℕ) : ℂ) = (n : ℂ) * (ζ + ((1 + u : ℕ) : ℂ)) by push_cast; ring,
        show (n : ℂ) * ζ + (((36 - u) * n + 1 : ℕ) : ℂ) = (n : ℂ) * (ζ + ((36 - u : ℕ) : ℂ)) + 1 by push_cast; ring,
        hG _ (by simp; linarith [Nat.cast_nonneg (α := ℝ) u]), hG1 _ (by simp; linarith [Nat.cast_nonneg (α := ℝ) (36 - u)]),
        mul_div_mul_left _ _ hsq_ne, ← Complex.exp_sub]
      congr 1
      have hsub : ((1 + u : ℕ) : ℂ) - ((36 - u : ℕ) : ℂ) = -((35 - 2 * u : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      linear_combination (n : ℂ) * Complex.log (n : ℂ) * hsub - (n : ℂ) * hsub
    rw [prod_congr rfl hc, ← Complex.exp_sum]; congr 1
    simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_neg_distrib, sum_const, Nat.card_Icc,
      show 10 + 1 - 1 = 10 by decide, nsmul_eq_mul, hsum35]; push_cast; ring
  have hcos : (-1 : ℂ) ^ n * Complex.cos ((π : ℂ) * ((n : ℂ) * ζ)) =
      (1 / 2 : ℂ) * Complex.exp ((n : ℂ) * (I * (π : ℂ) + I * (π : ℂ) * ζ)) *
        (1 + Complex.exp (-2 * I * (π : ℂ) * (n : ℂ) * ζ)) := by
    have hm1 : (-1 : ℂ) ^ n = Complex.exp ((n : ℂ) * (I * (π : ℂ))) := by
      rw [show (n : ℂ) * (I * (π : ℂ)) = (n : ℕ) * ((π : ℂ) * I) by ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    have h1 : Complex.exp ((n : ℂ) * (I * (π : ℂ))) * Complex.exp (((π : ℂ) * ((n : ℂ) * ζ)) * I) =
        Complex.exp ((n : ℂ) * (I * (π : ℂ) + I * (π : ℂ) * ζ)) := by rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp ((n : ℂ) * (I * (π : ℂ))) * Complex.exp (-((π : ℂ) * ((n : ℂ) * ζ)) * I) =
        Complex.exp ((n : ℂ) * (I * (π : ℂ) + I * (π : ℂ) * ζ)) * Complex.exp (-2 * I * (π : ℂ) * (n : ℂ) * ζ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [hm1, Complex.cos]
    calc Complex.exp ((n : ℂ) * (I * (π : ℂ))) * ((Complex.exp (((π : ℂ) * ((n : ℂ) * ζ)) * I) +
            Complex.exp (-((π : ℂ) * ((n : ℂ) * ζ)) * I)) / 2)
        = (1 / 2 : ℂ) * (Complex.exp ((n : ℂ) * (I * (π : ℂ))) * Complex.exp (((π : ℂ) * ((n : ℂ) * ζ)) * I) +
            Complex.exp ((n : ℂ) * (I * (π : ℂ))) * Complex.exp (-((π : ℂ) * ((n : ℂ) * ζ)) * I)) := by ring
      _ = _ := by rw [h1, h2]; ring
  have hpow7 : (n : ℂ) * Complex.exp (-8 * Complex.log (n : ℂ)) = ((n : ℂ) ^ 7)⁻¹ := by
    rw [show (-8 : ℂ) * Complex.log (n : ℂ) = -(((8 : ℕ) : ℂ) * Complex.log (n : ℂ)) by push_cast; ring,
      Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log hne, show (n : ℂ) ^ 8 = (n : ℂ) * (n : ℂ) ^ 7 by ring,
      mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  unfold G_n pref remTot wPot
  rw [hC_eq]
  have hreord : (-1 : ℂ) ^ n *
        (((2 * π : ℝ) : ℂ) ^ 2 * (∏ u ∈ Icc (1 : ℕ) 10, ((Real.sqrt ((35 - 2 * u : ℕ) : ℝ) : ℝ) : ℂ)) / 27 ^ 3 *
          Complex.exp ((78 * (n : ℂ) + 2) * Complex.log (n : ℂ) +
            (n : ℂ) * ((∑ u ∈ Icc (1 : ℕ) 10, ((35 - 2 * u : ℕ) : ℂ) * Complex.log ((35 - 2 * u : ℕ) : ℂ)) - 162 * Complex.log 27) -
            78 * (n : ℂ) + (∑ u ∈ Icc (1 : ℕ) 10, stirRem (((35 - 2 * u) * n : ℕ) : ℂ)) - 6 * stirRem ((27 * n : ℕ) : ℂ))) *
        (((37 * n : ℕ) : ℂ) + 2 * ((n : ℂ) * ζ)) *
        Complex.Gamma ((n : ℂ) * ζ) ^ 3 * Complex.Gamma (((27 * n + 1 : ℕ) : ℂ) - (n : ℂ) * ζ) ^ 3 *
        (Complex.Gamma ((n : ℂ) * ζ + ((64 * n + 1 : ℕ) : ℂ)) / Complex.Gamma ((n : ℂ) * ζ + ((37 * n + 1 : ℕ) : ℂ))) ^ 3 *
        (∏ u ∈ Icc (1 : ℕ) 10, (Complex.Gamma ((n : ℂ) * ζ + (((1 + u) * n : ℕ) : ℂ)) /
          Complex.Gamma ((n : ℂ) * ζ + (((36 - u) * n + 1 : ℕ) : ℂ)))) *
        Complex.cos ((π : ℂ) * ((n : ℂ) * ζ)) =
      (((2 * π : ℝ) : ℂ) ^ 2 * (∏ u ∈ Icc (1 : ℕ) 10, ((Real.sqrt ((35 - 2 * u : ℕ) : ℝ) : ℝ) : ℂ)) / 27 ^ 3) *
        ((n : ℂ) * (37 + 2 * ζ)) *
        ((-1 : ℂ) ^ n * Complex.cos ((π : ℂ) * ((n : ℂ) * ζ))) *
        Complex.exp ((78 * (n : ℂ) + 2) * Complex.log (n : ℂ) +
          (n : ℂ) * ((∑ u ∈ Icc (1 : ℕ) 10, ((35 - 2 * u : ℕ) : ℂ) * Complex.log ((35 - 2 * u : ℕ) : ℂ)) - 162 * Complex.log 27) -
          78 * (n : ℂ) + (∑ u ∈ Icc (1 : ℕ) 10, stirRem (((35 - 2 * u) * n : ℕ) : ℂ)) - 6 * stirRem ((27 * n : ℕ) : ℂ)) *
        (Complex.Gamma ((n : ℂ) * ζ) ^ 3 * Complex.Gamma (((27 * n + 1 : ℕ) : ℂ) - (n : ℂ) * ζ) ^ 3 *
          (Complex.Gamma ((n : ℂ) * ζ + ((64 * n + 1 : ℕ) : ℂ)) / Complex.Gamma ((n : ℂ) * ζ + ((37 * n + 1 : ℕ) : ℂ))) ^ 3) *
        (∏ u ∈ Icc (1 : ℕ) 10, (Complex.Gamma ((n : ℂ) * ζ + (((1 + u) * n : ℕ) : ℂ)) /
          Complex.Gamma ((n : ℂ) * ζ + (((36 - u) * n + 1 : ℕ) : ℂ)))) := by push_cast; ring
  rw [hreord, hcos, hP1, hP2]
  have hpi5 : ((2 * π : ℝ) : ℂ) ^ 2 * ((2 * π : ℝ) : ℂ) ^ 3 = ((2 * π : ℝ) : ℂ) ^ 5 := by ring
  set EC := (78 * (n : ℂ) + 2) * Complex.log (n : ℂ) +
    (n : ℂ) * ((∑ u ∈ Icc (1 : ℕ) 10, ((35 - 2 * u : ℕ) : ℂ) * Complex.log ((35 - 2 * u : ℕ) : ℂ)) - 162 * Complex.log 27) -
    78 * (n : ℂ) + (∑ u ∈ Icc (1 : ℕ) 10, stirRem (((35 - 2 * u) * n : ℕ) : ℂ)) - 6 * stirRem ((27 * n : ℕ) : ℂ)
  set E1 := 162 * (n : ℂ) * Complex.log (n : ℂ) +
    (n : ℂ) * (3 * ζ * Complex.log ζ + 3 * (27 - ζ) * Complex.log (27 - ζ) + 3 * (ζ + 64) * Complex.log (ζ + 64) -
      3 * (ζ + 37) * Complex.log (ζ + 37)) + (-(3 / 2 : ℂ) * Complex.log ζ + (3 / 2 : ℂ) * Complex.log (27 - ζ) +
      (3 / 2 : ℂ) * Complex.log (ζ + 64) - (3 / 2 : ℂ) * Complex.log (ζ + 37)) - 162 * (n : ℂ) +
    3 * stirRem ((n : ℂ) * ζ) + 3 * stirRem ((n : ℂ) * (27 - ζ)) + 3 * stirRem ((n : ℂ) * (ζ + 64)) - 3 * stirRem ((n : ℂ) * (ζ + 37))
  set E2 := (-240 * (n : ℂ) - 10) * Complex.log (n : ℂ) +
    (n : ℂ) * (∑ u ∈ Icc (1 : ℕ) 10, ((ζ + ((1 + u : ℕ) : ℂ)) * Complex.log (ζ + ((1 + u : ℕ) : ℂ)) -
      (ζ + ((36 - u : ℕ) : ℂ)) * Complex.log (ζ + ((36 - u : ℕ) : ℂ)))) -
    (1 / 2 : ℂ) * (∑ u ∈ Icc (1 : ℕ) 10, (Complex.log (ζ + ((1 + u : ℕ) : ℂ)) + Complex.log (ζ + ((36 - u : ℕ) : ℂ)))) +
    240 * (n : ℂ) + ∑ u ∈ Icc (1 : ℕ) 10, (stirRem ((n : ℂ) * (ζ + ((1 + u : ℕ) : ℂ))) - stirRem ((n : ℂ) * (ζ + ((36 - u : ℕ) : ℂ))))
  have hexp_all : Complex.exp ((n : ℂ) * (I * (π : ℂ) + I * (π : ℂ) * ζ)) * Complex.exp EC * Complex.exp E1 * Complex.exp E2 =
      Complex.exp (-8 * Complex.log (n : ℂ)) *
        Complex.exp (-(3 / 2 : ℂ) * Complex.log ζ + (3 / 2 : ℂ) * Complex.log (27 - ζ) +
          (3 / 2 : ℂ) * Complex.log (ζ + 64) - (3 / 2 : ℂ) * Complex.log (ζ + 37) -
          (1 / 2 : ℂ) * ∑ u ∈ Icc (1 : ℕ) 10, (Complex.log (ζ + ((1 + u : ℕ) : ℂ)) + Complex.log (ζ + ((36 - u : ℕ) : ℂ)))) *
        Complex.exp ((n : ℂ) * (I * (π : ℂ) + I * (π : ℂ) * ζ +
            (∑ u ∈ Icc (1 : ℕ) 10, (((35 - 2 * u : ℕ) : ℂ) * Complex.log ((35 - 2 * u : ℕ) : ℂ))) -
            162 * Complex.log 27 + 3 * ζ * Complex.log ζ + 3 * (27 - ζ) * Complex.log (27 - ζ) +
            3 * (ζ + 64) * Complex.log (ζ + 64) - 3 * (ζ + 37) * Complex.log (ζ + 37) +
            ∑ u ∈ Icc (1 : ℕ) 10, ((ζ + ((1 + u : ℕ) : ℂ)) * Complex.log (ζ + ((1 + u : ℕ) : ℂ)) -
              (ζ + ((36 - u : ℕ) : ℂ)) * Complex.log (ζ + ((36 - u : ℕ) : ℂ)))) +
          ((∑ u ∈ Icc (1 : ℕ) 10, stirRem (((35 - 2 * u) * n : ℕ) : ℂ)) - 6 * stirRem ((27 * n : ℕ) : ℂ) +
            3 * stirRem ((n : ℂ) * ζ) + 3 * stirRem ((n : ℂ) * (27 - ζ)) + 3 * stirRem ((n : ℂ) * (ζ + 64)) -
            3 * stirRem ((n : ℂ) * (ζ + 37)) + ∑ u ∈ Icc (1 : ℕ) 10, (stirRem ((n : ℂ) * (ζ + ((1 + u : ℕ) : ℂ))) -
              stirRem ((n : ℂ) * (ζ + ((36 - u : ℕ) : ℂ)))))) := by
    simp only [← Complex.exp_add]; congr 1; dsimp only [EC, E1, E2]; ring
  calc _ = ((2 * π : ℝ) : ℂ) ^ 2 * ((2 * π : ℝ) : ℂ) ^ 3 *
          (∏ u ∈ Icc (1 : ℕ) 10, ((Real.sqrt ((35 - 2 * u : ℕ) : ℝ) : ℝ) : ℂ)) / (2 * 27 ^ 3) *
          (37 + 2 * ζ) * (1 + Complex.exp (-2 * I * (π : ℂ) * (n : ℂ) * ζ)) *
          ((n : ℂ) * (Complex.exp ((n : ℂ) * (I * (π : ℂ) + I * (π : ℂ) * ζ)) * Complex.exp EC * Complex.exp E1 * Complex.exp E2)) := by ring
    _ = _ := by rw [hpi5, hexp_all, ← mul_assoc (n : ℂ), ← mul_assoc (n : ℂ), hpow7]; ring

lemma pref_ne_zero {ζ : ℂ} (h0 : 0 < ζ.re) : pref ζ ≠ 0 := by
  unfold pref
  refine mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero 5 (ofReal_ne_zero.mpr (by positivity))) ?_)
    (by norm_num)) (ne_zero_of_re_pos (by simp; linarith))) (Complex.exp_ne_zero _)
  exact prod_ne_zero_iff.mpr fun u hu ↦ ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := (mem_Icc.mp hu).2; omega))).ne'

lemma pref_continuousAt {ζ : ℂ} (h0 : 0 < ζ.re) (h27 : ζ.re < 27) : ContinuousAt pref ζ := by
  have hcl : ∀ c : ℂ, 0 < (ζ + c).re → ContinuousAt (fun w : ℂ ↦ Complex.log (w + c)) ζ := fun c hc ↦ by
    simpa [Function.comp_def] using ((Complex.hasDerivAt_log (Or.inl hc)).comp ζ ((hasDerivAt_id' ζ).add_const c)).continuousAt
  have hcl27 : ContinuousAt (fun w : ℂ ↦ Complex.log (27 - w)) ζ := by
    have hlin : HasDerivAt (fun w : ℂ ↦ (27 : ℂ) - w) (-1) ζ := by
      rw [show (-1 : ℂ) = 0 - 1 by ring]; exact (hasDerivAt_const ζ (27 : ℂ)).fun_sub (hasDerivAt_id' ζ)
    simpa [Function.comp_def] using ((Complex.hasDerivAt_log (Or.inl (by simp; linarith))).comp ζ hlin).continuousAt
  unfold pref
  refine ((continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).mul ?_)
  refine Complex.continuous_exp.continuousAt.comp ?_
  refine ((((continuousAt_const.mul (Complex.hasDerivAt_log (Or.inl h0)).continuousAt).add (continuousAt_const.mul hcl27)).add
    (continuousAt_const.mul (hcl 64 (by simp; linarith)))).sub (continuousAt_const.mul (hcl 37 (by simp; linarith)))).sub
    (continuousAt_const.mul (tendsto_finsetSum _ fun u _ ↦
      (hcl ((1 + u : ℕ) : ℂ) (by simp; positivity)).add (hcl ((36 - u : ℕ) : ℂ) (by simp; positivity))))

lemma pref_norm_le : ∃ C > 0, ∀ ζ : ℂ, 234 / 10 ≤ ζ.re → ζ.re ≤ 236 / 10 → ‖pref ζ‖ ≤ C := by
  set K : ℝ := ‖((2 * π : ℝ) : ℂ) ^ 5 * (∏ u ∈ Icc (1 : ℕ) 10, ((Real.sqrt ((35 - 2 * u : ℕ) : ℝ) : ℝ) : ℂ)) / (2 * 27 ^ 3)‖
  refine ⟨(K + 1) * 4 * Real.exp 2, by positivity, fun ζ h1 h2 ↦ ?_⟩
  unfold pref
  rw [norm_mul, norm_mul, Complex.norm_exp]
  have hre : (-(3 / 2 : ℂ) * Complex.log ζ + (3 / 2 : ℂ) * Complex.log (27 - ζ) +
        (3 / 2 : ℂ) * Complex.log (ζ + 64) - (3 / 2 : ℂ) * Complex.log (ζ + 37) -
        (1 / 2 : ℂ) * ∑ u ∈ Icc (1 : ℕ) 10, (Complex.log (ζ + ((1 + u : ℕ) : ℂ)) + Complex.log (ζ + ((36 - u : ℕ) : ℂ)))).re =
      (3 / 2) * (Real.log ‖27 - ζ‖ - Real.log ‖ζ‖) + (3 / 2) * (Real.log ‖ζ + 64‖ - Real.log ‖ζ + 37‖) -
      (1 / 2) * ∑ u ∈ Icc (1 : ℕ) 10, (Real.log ‖ζ + ((1 + u : ℕ) : ℂ)‖ + Real.log ‖ζ + ((36 - u : ℕ) : ℂ)‖) := by
    simp [Complex.log_re, Complex.re_sum]; ring
  rw [hre]
  have h27 : Real.log ‖27 - ζ‖ ≤ Real.log ‖ζ‖ := by
    refine Real.log_le_log (norm_pos_iff.mpr (ne_zero_of_re_pos (by simp; linarith))) ?_
    have : ‖27 - ζ‖ ^ 2 ≤ ‖ζ‖ ^ 2 := by simp only [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (27 - ζ), norm_nonneg ζ]
  have h64 : (3 / 2) * (Real.log ‖ζ + 64‖ - Real.log ‖ζ + 37‖) ≤ 2 := by
    have hp1 : 0 < ‖ζ + 37‖ := norm_pos_iff.mpr (ne_zero_of_re_pos (by simp; linarith))
    have hp2 : 0 < ‖ζ + 64‖ := norm_pos_iff.mpr (ne_zero_of_re_pos (by simp; linarith))
    have hle : ‖ζ + 64‖ ≤ 2 * ‖ζ + 37‖ := by
      have : ‖ζ + 64‖ ^ 2 ≤ (2 * ‖ζ + 37‖) ^ 2 := by simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
      nlinarith [norm_nonneg (ζ + 64), norm_nonneg (ζ + 37)]
    rw [← Real.log_div hp2.ne' hp1.ne']
    have hlog := (Real.log_le_log (div_pos hp2 hp1) ((div_le_iff₀ hp1).mpr hle)).trans ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)))
    linarith
  have hsum_ge : Real.log ‖ζ + 2‖ + Real.log ‖ζ + 35‖ ≤
      ∑ u ∈ Icc (1 : ℕ) 10, (Real.log ‖ζ + ((1 + u : ℕ) : ℂ)‖ + Real.log ‖ζ + ((36 - u : ℕ) : ℂ)‖) := by
    have hnn : ∀ u ∈ Icc (1 : ℕ) 10, 0 ≤ Real.log ‖ζ + ((1 + u : ℕ) : ℂ)‖ + Real.log ‖ζ + ((36 - u : ℕ) : ℂ)‖ := fun u _ ↦
      add_nonneg (Real.log_nonneg (by calc (1 : ℝ) ≤ (ζ + ((1 + u : ℕ) : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) u]
        _ ≤ _ := Complex.re_le_norm _))
        (Real.log_nonneg (by calc (1 : ℝ) ≤ (ζ + ((36 - u : ℕ) : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) (36 - u)]
        _ ≤ _ := Complex.re_le_norm _))
    have h1mem : (1 : ℕ) ∈ Icc (1 : ℕ) 10 := by decide
    have := single_le_sum hnn h1mem
    simpa using this
  have h37 : ‖37 + 2 * ζ‖ * Real.exp (-(1 / 2) * (Real.log ‖ζ + 2‖ + Real.log ‖ζ + 35‖)) ≤ 4 := by
    have ha : 0 < ‖ζ + 2‖ := norm_pos_iff.mpr (ne_zero_of_re_pos (by simp; linarith))
    have hb : 0 < ‖ζ + 35‖ := norm_pos_iff.mpr (ne_zero_of_re_pos (by simp; linarith))
    have h1a : ‖37 + 2 * ζ‖ ^ 2 ≤ (4 * ‖ζ + 2‖) ^ 2 := by
      simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have h1b : ‖37 + 2 * ζ‖ ^ 2 ≤ (4 * ‖ζ + 35‖) ^ 2 := by
      simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have hmul : ‖37 + 2 * ζ‖ ^ 2 ≤ 16 * (‖ζ + 2‖ * ‖ζ + 35‖) := by nlinarith [norm_nonneg (37 + 2 * ζ), ha, hb]
    have hexp : Real.exp (-(1 / 2) * (Real.log ‖ζ + 2‖ + Real.log ‖ζ + 35‖)) = (Real.sqrt (‖ζ + 2‖ * ‖ζ + 35‖))⁻¹ := by
      rw [← Real.log_mul ha.ne' hb.ne', neg_mul, Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos ha hb), mul_comm]
    rw [hexp, ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos ha hb))]
    have : ‖37 + 2 * ζ‖ ^ 2 ≤ (4 * Real.sqrt (‖ζ + 2‖ * ‖ζ + 35‖)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_pos ha hb).le]; linarith
    nlinarith [norm_nonneg (37 + 2 * ζ), Real.sqrt_nonneg (‖ζ + 2‖ * ‖ζ + 35‖)]
  have hexp_le : Real.exp ((3 / 2) * (Real.log ‖27 - ζ‖ - Real.log ‖ζ‖) + (3 / 2) * (Real.log ‖ζ + 64‖ - Real.log ‖ζ + 37‖) -
        (1 / 2) * ∑ u ∈ Icc (1 : ℕ) 10, (Real.log ‖ζ + ((1 + u : ℕ) : ℂ)‖ + Real.log ‖ζ + ((36 - u : ℕ) : ℂ)‖)) ≤
      Real.exp (-(1 / 2) * (Real.log ‖ζ + 2‖ + Real.log ‖ζ + 35‖)) * Real.exp 2 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  calc K * ‖37 + 2 * ζ‖ * Real.exp _
      ≤ (K + 1) * (‖37 + 2 * ζ‖ * (Real.exp (-(1 / 2) * (Real.log ‖ζ + 2‖ + Real.log ‖ζ + 35‖)) * Real.exp 2)) := by
        have hK : 0 ≤ K := norm_nonneg _
        have h1' := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg (37 + 2 * ζ))
        have h2' := mul_le_mul (by linarith : K ≤ K + 1) h1' (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (by linarith)
        linarith
    _ = (K + 1) * (‖37 + 2 * ζ‖ * Real.exp (-(1 / 2) * (Real.log ‖ζ + 2‖ + Real.log ‖ζ + 35‖))) * Real.exp 2 := by ring
    _ ≤ (K + 1) * 4 * Real.exp 2 := by
        have hK : 0 ≤ K := norm_nonneg _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h37 (by linarith)) (Real.exp_pos 2).le

lemma remTot_norm_le {n : ℕ} {ζ : ℂ} (hn : 1 ≤ n) (h1 : 234 / 10 ≤ ζ.re) (h2 : ζ.re ≤ 236 / 10) :
    ‖remTot n ζ‖ ≤ 96 / (n : ℝ) := by
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hst : ∀ c : ℂ, 3 ≤ c.re → ‖stirRem ((n : ℂ) * c)‖ ≤ 2 / (n : ℝ) := fun c hc ↦ by
    have hre : 0 < ((n : ℂ) * c).re := by simp [mul_pos hnp (by linarith : 0 < c.re)]
    have hge : 3 * (n : ℝ) ≤ ‖(n : ℂ) * c‖ := by
      calc 3 * (n : ℝ) ≤ (n : ℝ) * c.re := by nlinarith
        _ = ((n : ℂ) * c).re := by simp
        _ ≤ _ := Complex.re_le_norm _
    refine (norm_stirRem_le hre (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])).trans ?_
    rw [show (2 : ℝ) / (n : ℝ) = 6 / (3 * (n : ℝ)) by ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hge
  have hstN : ∀ k : ℕ, 3 ≤ k → ‖stirRem ((k * n : ℕ) : ℂ)‖ ≤ 2 / (n : ℝ) := fun k hk ↦ by
    simpa [Nat.cast_mul, mul_comm] using hst (k : ℂ) (by simp; exact_mod_cast hk)
  unfold remTot
  have hs1 : ‖∑ u ∈ Icc (1 : ℕ) 10, stirRem (((35 - 2 * u) * n : ℕ) : ℂ)‖ ≤ 20 / (n : ℝ) :=
    (norm_sum_le _ _).trans (by
      calc _ ≤ ∑ _u ∈ Icc (1 : ℕ) 10, (2 / (n : ℝ)) := sum_le_sum fun u hu ↦ hstN _ (by have := (mem_Icc.mp hu).2; omega)
        _ = 20 / (n : ℝ) := by rw [sum_const, Nat.card_Icc, show 10 + 1 - 1 = 10 by decide, nsmul_eq_mul]; ring)
  have hs2 : ‖∑ u ∈ Icc (1 : ℕ) 10, (stirRem ((n : ℂ) * (ζ + ((1 + u : ℕ) : ℂ))) -
      stirRem ((n : ℂ) * (ζ + ((36 - u : ℕ) : ℂ))))‖ ≤ 40 / (n : ℝ) :=
    (norm_sum_le _ _).trans (by
      calc _ ≤ ∑ _u ∈ Icc (1 : ℕ) 10, (4 / (n : ℝ)) := sum_le_sum fun u _ ↦ (norm_sub_le _ _).trans (by
              have ha := hst (ζ + ((1 + u : ℕ) : ℂ)) (by rw [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) (1 + u)])
              have hb := hst (ζ + ((36 - u : ℕ) : ℂ)) (by rw [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) (36 - u)])
              rw [show (4 : ℝ) / (n : ℝ) = 2 / (n : ℝ) + 2 / (n : ℝ) by ring]; exact add_le_add ha hb)
        _ = 40 / (n : ℝ) := by rw [sum_const, Nat.card_Icc, show 10 + 1 - 1 = 10 by decide, nsmul_eq_mul]; ring)
  have h6 : ‖(6 : ℂ) * stirRem ((27 * n : ℕ) : ℂ)‖ ≤ 12 / (n : ℝ) := by
    rw [norm_mul, Complex.norm_ofNat, show (12 : ℝ) / (n : ℝ) = 6 * (2 / (n : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (hstN 27 (by decide)) (by norm_num)
  have h3a : ‖(3 : ℂ) * stirRem ((n : ℂ) * ζ)‖ ≤ 6 / (n : ℝ) := by
    rw [norm_mul, Complex.norm_ofNat, show (6 : ℝ) / (n : ℝ) = 3 * (2 / (n : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (hst _ (by linarith)) (by norm_num)
  have h3b : ‖(3 : ℂ) * stirRem ((n : ℂ) * (27 - ζ))‖ ≤ 6 / (n : ℝ) := by
    rw [norm_mul, Complex.norm_ofNat, show (6 : ℝ) / (n : ℝ) = 3 * (2 / (n : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (hst _ (by simp; linarith)) (by norm_num)
  have h3c : ‖(3 : ℂ) * stirRem ((n : ℂ) * (ζ + 64))‖ ≤ 6 / (n : ℝ) := by
    rw [norm_mul, Complex.norm_ofNat, show (6 : ℝ) / (n : ℝ) = 3 * (2 / (n : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (hst _ (by simp; linarith)) (by norm_num)
  have h3d : ‖(3 : ℂ) * stirRem ((n : ℂ) * (ζ + 37))‖ ≤ 6 / (n : ℝ) := by
    rw [norm_mul, Complex.norm_ofNat, show (6 : ℝ) / (n : ℝ) = 3 * (2 / (n : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (hst _ (by simp; linarith)) (by norm_num)
  have t1 := norm_add_le ((∑ u ∈ Icc (1 : ℕ) 10, stirRem (((35 - 2 * u) * n : ℕ) : ℂ)) - 6 * stirRem ((27 * n : ℕ) : ℂ) +
    3 * stirRem ((n : ℂ) * ζ) + 3 * stirRem ((n : ℂ) * (27 - ζ)) + 3 * stirRem ((n : ℂ) * (ζ + 64)) - 3 * stirRem ((n : ℂ) * (ζ + 37)))
    (∑ u ∈ Icc (1 : ℕ) 10, (stirRem ((n : ℂ) * (ζ + ((1 + u : ℕ) : ℂ))) - stirRem ((n : ℂ) * (ζ + ((36 - u : ℕ) : ℂ)))))
  have t2 := norm_sub_le ((∑ u ∈ Icc (1 : ℕ) 10, stirRem (((35 - 2 * u) * n : ℕ) : ℂ)) - 6 * stirRem ((27 * n : ℕ) : ℂ) +
    3 * stirRem ((n : ℂ) * ζ) + 3 * stirRem ((n : ℂ) * (27 - ζ)) + 3 * stirRem ((n : ℂ) * (ζ + 64))) (3 * stirRem ((n : ℂ) * (ζ + 37)))
  have t3 := norm_add_le ((∑ u ∈ Icc (1 : ℕ) 10, stirRem (((35 - 2 * u) * n : ℕ) : ℂ)) - 6 * stirRem ((27 * n : ℕ) : ℂ) +
    3 * stirRem ((n : ℂ) * ζ) + 3 * stirRem ((n : ℂ) * (27 - ζ))) (3 * stirRem ((n : ℂ) * (ζ + 64)))
  have t4 := norm_add_le ((∑ u ∈ Icc (1 : ℕ) 10, stirRem (((35 - 2 * u) * n : ℕ) : ℂ)) - 6 * stirRem ((27 * n : ℕ) : ℂ) +
    3 * stirRem ((n : ℂ) * ζ)) (3 * stirRem ((n : ℂ) * (27 - ζ)))
  have t5 := norm_add_le ((∑ u ∈ Icc (1 : ℕ) 10, stirRem (((35 - 2 * u) * n : ℕ) : ℂ)) - 6 * stirRem ((27 * n : ℕ) : ℂ))
    (3 * stirRem ((n : ℂ) * ζ))
  have t6 := norm_sub_le (∑ u ∈ Icc (1 : ℕ) 10, stirRem (((35 - 2 * u) * n : ℕ) : ℂ)) (6 * stirRem ((27 * n : ℕ) : ℂ))
  have hsum : (20 : ℝ) / (n : ℝ) + 12 / (n : ℝ) + 6 / (n : ℝ) + 6 / (n : ℝ) + 6 / (n : ℝ) + 6 / (n : ℝ) + 40 / (n : ℝ) = 96 / (n : ℝ) := by ring
  linarith

/- ### Part 5E: Conjugate symmetry, Gaussian Laplace asymptotic, and nonvanishing -/

lemma G_n_conj (n : ℕ) (z : ℂ) : starRingEnd ℂ (G_n n z) = G_n n (starRingEnd ℂ z) := by
  unfold G_n
  have hC : starRingEnd ℂ (C_n n : ℂ) = (C_n n : ℂ) := by
    rw [show (C_n n : ℂ) = ((C_n n : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  simp only [map_mul, map_div₀, map_pow, map_add, map_sub, map_prod, map_neg, map_one,
    map_natCast, map_ofNat, ← Complex.Gamma_conj, ← Complex.cos_conj, Complex.conj_ofReal, hC]

lemma integrable_dom (C : ℝ) : Integrable (fun s : ℝ ↦ C * (Real.exp (-(s ^ 2) / 280) + Real.exp (-|s| / 10))) := by
  have h1 : Integrable (fun s : ℝ ↦ Real.exp (-(1 / 280 : ℝ) * s ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)
  have h2 : Integrable (fun s : ℝ ↦ Real.exp (-|s| / 10)) := by
    have hp : IntegrableOn (fun s : ℝ ↦ Real.exp (-(1 / 10 : ℝ) * s)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    have hn : IntegrableOn (fun s : ℝ ↦ Real.exp ((1 / 10 : ℝ) * s)) (Set.Iic 0) :=
      integrableOn_exp_mul_Iic (by norm_num) 0
    have ha : IntegrableOn (fun s : ℝ ↦ Real.exp (-|s| / 10)) (Set.Ioi 0) := hp.congr_fun (fun s hs ↦ by
      rw [abs_of_pos hs]; ring_nf) measurableSet_Ioi
    have hb : IntegrableOn (fun s : ℝ ↦ Real.exp (-|s| / 10)) (Set.Iic 0) := hn.congr_fun (fun s hs ↦ by
      rw [abs_of_nonpos hs]; ring_nf) measurableSet_Iic
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hb.union ha
  exact ((h1.congr (Eventually.of_forall fun s ↦ by ring_nf)).add h2).const_mul C

lemma wPot_taylor_bound {z₀ δ : ℂ} (hz₀_re : (234 / 10 : ℝ) ≤ z₀.re ∧ z₀.re ≤ 236 / 10)
    (hdw0 : dwPot z₀ = 0) (hδ_half : ‖δ‖ ≤ 1 / 2) :
    ‖wPot (z₀ + δ) - wPot z₀ - (ddwPot z₀ / 2) * δ ^ 2‖ ≤ 2 * ‖δ‖ ^ 3 := by
  have hre_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 22 ≤ (z₀ + (t : ℂ) * δ).re ∧ (z₀ + (t : ℂ) * δ).re ≤ 25 := fun t ht ↦ by
    have : |((t : ℂ) * δ).re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg δ])
    simp only [add_re]; constructor <;> linarith [(abs_le.mp this).1, (abs_le.mp this).2, hz₀_re.1, hz₀_re.2]
  have hball : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖dddwPot (z₀ + (t : ℂ) * δ)‖ ≤ 2 := fun t ht ↦ by
    have hre_t := hre_seg t ht
    have hinv : ∀ (c : ℂ) (r : ℝ), 0 < r → r ≤ c.re → ‖(1 : ℂ) / c ^ 2‖ ≤ 1 / r ^ 2 := fun c r h1 h2 ↦ by
      rw [one_div, norm_inv, norm_pow, ← one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [h2.trans (Complex.re_le_norm c)])
    have hinv3 : ∀ (c : ℂ) (r : ℝ), 0 < r → r ≤ c.re → ‖(3 : ℂ) / c ^ 2‖ ≤ 3 / r ^ 2 := fun c r h1 h2 ↦ by
      rw [show (3 : ℂ) / c ^ 2 = 3 * (1 / c ^ 2) by ring, norm_mul, Complex.norm_ofNat, show (3 : ℝ) / r ^ 2 = 3 * (1 / r ^ 2) by ring]
      linarith [hinv c r h1 h2]
    set z := z₀ + (t : ℂ) * δ
    unfold dddwPot
    have b1 : ‖(-3 : ℂ) / z ^ 2‖ ≤ 3 / 20 ^ 2 := by rw [neg_div, norm_neg]; exact hinv3 z 20 (by norm_num) (by linarith)
    have b2 : ‖(3 : ℂ) / (27 - z) ^ 2‖ ≤ 3 / 2 ^ 2 := hinv3 (27 - z) 2 (by norm_num) (by simp; linarith)
    have b3 : ‖(3 : ℂ) / (z + 64) ^ 2‖ ≤ 3 / 80 ^ 2 := hinv3 (z + 64) 80 (by norm_num) (by simp; linarith)
    have b4 : ‖(3 : ℂ) / (z + 37) ^ 2‖ ≤ 3 / 50 ^ 2 := hinv3 (z + 37) 50 (by norm_num) (by simp; linarith)
    have b5 : ‖∑ u ∈ Icc (1 : ℕ) 10, (-1 / (z + ((1 + u : ℕ) : ℂ)) ^ 2 + 1 / (z + ((36 - u : ℕ) : ℂ)) ^ 2)‖ ≤ 10 * (2 / 20 ^ 2) :=
      (norm_sum_le _ _).trans (by
        calc _ ≤ ∑ _u ∈ Icc (1 : ℕ) 10, (2 / (20 : ℝ) ^ 2) := sum_le_sum fun u _ ↦ (norm_add_le _ _).trans (by
                rw [neg_div, norm_neg]
                linarith [hinv (z + ((1 + u : ℕ) : ℂ)) 20 (by norm_num) (by simp; linarith [Nat.cast_nonneg (α := ℝ) u]),
                  hinv (z + ((36 - u : ℕ) : ℂ)) 20 (by norm_num) (by simp; linarith [Nat.cast_nonneg (α := ℝ) (36 - u)])])
          _ = _ := by norm_num)
    have t1 := norm_add_le (-3 / z ^ 2 + 3 / (27 - z) ^ 2 - 3 / (z + 64) ^ 2 + 3 / (z + 37) ^ 2)
      (∑ u ∈ Icc (1 : ℕ) 10, (-1 / (z + ((1 + u : ℕ) : ℂ)) ^ 2 + 1 / (z + ((36 - u : ℕ) : ℂ)) ^ 2))
    have t2 := norm_add_le (-3 / z ^ 2 + 3 / (27 - z) ^ 2 - 3 / (z + 64) ^ 2) (3 / (z + 37) ^ 2)
    have t3 := norm_sub_le (-3 / z ^ 2 + 3 / (27 - z) ^ 2) (3 / (z + 64) ^ 2)
    have t4 := norm_add_le (-3 / z ^ 2) (3 / (27 - z) ^ 2)
    linarith
  let g (t : ℝ) : ℂ := wPot (z₀ + (t : ℂ) * δ) - wPot z₀ - (t : ℂ) ^ 2 * (ddwPot z₀ / 2) * δ ^ 2
  have hline : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ z₀ + (v : ℂ) * δ) δ u := fun u ↦ by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const δ).const_add z₀
  have hgd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g ((dwPot (z₀ + (t : ℂ) * δ) - (t : ℂ) * ddwPot z₀ * δ) * δ) t := fun t ht ↦ by
    have h1 := (hasDerivAt_wPot (by linarith [(hre_seg t ht).1]) (by linarith [(hre_seg t ht).2])).scomp t (hline t)
    rw [smul_eq_mul] at h1
    have h2 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 2 * (ddwPot z₀ / 2) * δ ^ 2) (2 * (t : ℂ) * (ddwPot z₀ / 2) * δ ^ 2) t := by
      have hb := ((Complex.ofRealCLM.hasDerivAt (x := t)).pow 2).mul_const ((ddwPot z₀ / 2) * δ ^ 2)
      simp only [Complex.ofRealCLM_apply, ofReal_one, mul_one, Pi.pow_apply] at hb
      rw [show ((2 : ℕ) : ℂ) * (t : ℂ) ^ (2 - 1) * ((ddwPot z₀ / 2) * δ ^ 2) = 2 * (t : ℂ) * (ddwPot z₀ / 2) * δ ^ 2 by push_cast; ring] at hb
      exact hb.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by ring)
    have h3 := (h1.sub_const (wPot z₀)).fun_sub h2
    rw [show δ * dwPot (z₀ + (t : ℂ) * δ) - 2 * (t : ℂ) * (ddwPot z₀ / 2) * δ ^ 2 =
      (dwPot (z₀ + (t : ℂ) * δ) - (t : ℂ) * ddwPot z₀ * δ) * δ by ring] at h3
    exact h3
  have hgd_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(dwPot (z₀ + (t : ℂ) * δ) - (t : ℂ) * ddwPot z₀ * δ) * δ‖ ≤ 2 * ‖δ‖ ^ 3 := fun t ht ↦ by
    let h (u : ℝ) : ℂ := dwPot (z₀ + (u : ℂ) * δ) - (u : ℂ) * ddwPot z₀ * δ
    have hhd : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt h ((ddwPot (z₀ + (u : ℂ) * δ) - ddwPot z₀) * δ) u := fun u hu ↦ by
      have h1 := (hasDerivAt_dwPot (by linarith [(hre_seg u ⟨hu.1, hu.2.trans ht.2⟩).1])
        (by linarith [(hre_seg u ⟨hu.1, hu.2.trans ht.2⟩).2])).scomp u (hline u)
      rw [smul_eq_mul] at h1
      have h2 : HasDerivAt (fun v : ℝ ↦ (v : ℂ) * ddwPot z₀ * δ) (ddwPot z₀ * δ) u := by
        have hb := (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (ddwPot z₀ * δ)
        simp only [Complex.ofRealCLM_apply, ofReal_one, one_mul] at hb
        exact hb.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by ring)
      have h3 := h1.fun_sub h2
      rw [show δ * ddwPot (z₀ + (u : ℂ) * δ) - ddwPot z₀ * δ = (ddwPot (z₀ + (u : ℂ) * δ) - ddwPot z₀) * δ by ring] at h3
      exact h3
    have hhd_bd : ∀ u ∈ Set.Icc (0 : ℝ) t, ‖(ddwPot (z₀ + (u : ℂ) * δ) - ddwPot z₀) * δ‖ ≤ 2 * ‖δ‖ ^ 2 := fun u hu ↦ by
      have hd2_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Set.Icc (0 : ℝ) u) (f := fun v : ℝ ↦ ddwPot (z₀ + (v : ℂ) * δ))
        (f' := fun v : ℝ ↦ δ * dddwPot (z₀ + (v : ℂ) * δ)) (C := 2 * ‖δ‖)
        (fun v hv ↦ by
          have h1 := (hasDerivAt_ddwPot (by linarith [(hre_seg v ⟨hv.1, hv.2.trans (hu.2.trans ht.2)⟩).1])
            (by linarith [(hre_seg v ⟨hv.1, hv.2.trans (hu.2.trans ht.2)⟩).2])).scomp v (hline v)
          rw [smul_eq_mul] at h1; exact h1.hasDerivWithinAt)
        (fun v hv ↦ by rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hball v ⟨hv.1, hv.2.trans (hu.2.trans ht.2)⟩) (norm_nonneg δ))
        (convex_Icc 0 u) (Set.left_mem_Icc.mpr hu.1) (Set.right_mem_Icc.mpr hu.1)
      simp only [ofReal_zero, zero_mul, add_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hu.1] at hd2_mvt
      have hle : 2 * ‖δ‖ * u ≤ 2 * ‖δ‖ := by nlinarith [hu.2, ht.2, norm_nonneg δ]
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hd2_mvt.trans hle) (norm_nonneg δ)).trans (by linarith [show 2 * ‖δ‖ * ‖δ‖ = 2 * ‖δ‖ ^ 2 by ring])
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.Icc (0 : ℝ) t) (f := h) (f' := fun u ↦ (ddwPot (z₀ + (u : ℂ) * δ) - ddwPot z₀) * δ) (C := 2 * ‖δ‖ ^ 2)
      (fun u hu ↦ (hhd u hu).hasDerivWithinAt) hhd_bd (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1)
    simp only [h, ofReal_zero, zero_mul, add_zero, hdw0, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmvt
    have hle : 2 * ‖δ‖ ^ 2 * t ≤ 2 * ‖δ‖ ^ 2 := by nlinarith [ht.2, sq_nonneg ‖δ‖]
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (hmvt.trans hle) (norm_nonneg δ)).trans (by linarith [show 2 * ‖δ‖ ^ 2 * ‖δ‖ = 2 * ‖δ‖ ^ 3 by ring])
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (0 : ℝ) 1) (f := g) (f' := fun t ↦ (dwPot (z₀ + (t : ℂ) * δ) - (t : ℂ) * ddwPot z₀ * δ) * δ) (C := 2 * ‖δ‖ ^ 3)
    (fun t ht ↦ (hgd t ht).hasDerivWithinAt) hgd_bd (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [g] using hmvt

lemma tendsto_quad_saddle {z₀ : ℂ} {x : ℕ → ℝ} (s : ℝ)
    (hz₀_re : (234 / 10 : ℝ) ≤ z₀.re ∧ z₀.re ≤ 236 / 10)
    (hdw0 : dwPot z₀ = 0) (hd2_norm0 : ‖ddwPot z₀‖ ≤ 1)
    (hx_dist : ∀ n : ℕ, 1 ≤ n → |x n - z₀.re| ≤ 1 / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) * (wPot ((x n : ℂ) + ((z₀.im + s / Real.sqrt (n : ℝ) : ℝ) : ℂ) * I) - wPot z₀))
      atTop (𝓝 (-(ddwPot z₀ / 2) * (s : ℂ) ^ 2)) := by
  have hinv_sq : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hinv_sq.const_mul (1 + 2 * |s| + 2 * (1 + |s|) ^ 3))
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((2 * (1 + |s|)) ^ 2)
  filter_upwards [eventually_ge_atTop (max N0 50)] with n hn
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnp
  set ζ : ℂ := (x n : ℂ) + ((z₀.im + s / Real.sqrt (n : ℝ) : ℝ) : ℂ) * I
  set δ : ℂ := ζ - z₀
  have hδ_eq : δ = ((x n - z₀.re : ℝ) : ℂ) + ((s / Real.sqrt (n : ℝ) : ℝ) : ℂ) * I :=
    Complex.ext (by simp [δ, ζ]) (by simp [δ, ζ])
  have hδ_le : ‖δ‖ ≤ (1 + |s|) / Real.sqrt (n : ℝ) := by
    rw [hδ_eq]
    have h1 : ‖((x n - z₀.re : ℝ) : ℂ)‖ ≤ 1 / Real.sqrt (n : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hx_dist n (by omega)).trans (div_le_div_of_nonneg_left zero_le_one hsqp (by
        have : (Real.sqrt (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hnp.le]; nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)]
        nlinarith [hsqp]))
    have h2 : ‖((s / Real.sqrt (n : ℝ) : ℝ) : ℂ) * I‖ = |s| / Real.sqrt (n : ℝ) := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hsqp]
    exact (norm_add_le _ _).trans (by rw [h2, add_div]; linarith)
  have hδ_half : ‖δ‖ ≤ 1 / 2 := by
    have hgt : 2 * (1 + |s|) < Real.sqrt (n : ℝ) := by
      rw [Real.lt_sqrt (by positivity)]
      exact hN0.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
    exact hδ_le.trans (by rw [div_le_iff₀ hsqp]; linarith)
  have htaylor : ‖wPot ζ - wPot z₀ - (ddwPot z₀ / 2) * δ ^ 2‖ ≤ 2 * ‖δ‖ ^ 3 := by
    simpa [δ] using wPot_taylor_bound hz₀_re hdw0 hδ_half
  have hquad_diff : ‖(n : ℂ) * ((ddwPot z₀ / 2) * δ ^ 2) - (-(ddwPot z₀ / 2) * (s : ℂ) ^ 2)‖ ≤ (1 + 2 * |s|) / Real.sqrt (n : ℝ) := by
    have hsq_eq : (n : ℂ) * δ ^ 2 + (s : ℂ) ^ 2 =
        (n : ℂ) * ((x n - z₀.re : ℝ) : ℂ) ^ 2 + 2 * ((n : ℂ) * ((x n - z₀.re : ℝ) : ℂ) * ((s / Real.sqrt (n : ℝ) : ℝ) : ℂ) * I) := by
      rw [hδ_eq]
      have h1 : (n : ℂ) * ((s / Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 = (s : ℂ) ^ 2 := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, ← ofReal_pow, ← ofReal_mul, div_pow, Real.sq_sqrt hnp.le,
          mul_div_cancel₀ _ hnp.ne']; push_cast; rfl
      have h2 : (n : ℂ) * (((x n - z₀.re : ℝ) : ℂ) + ((s / Real.sqrt (n : ℝ) : ℝ) : ℂ) * I) ^ 2 =
          (n : ℂ) * ((x n - z₀.re : ℝ) : ℂ) ^ 2 + 2 * ((n : ℂ) * ((x n - z₀.re : ℝ) : ℂ) * ((s / Real.sqrt (n : ℝ) : ℝ) : ℂ) * I) -
          (n : ℂ) * ((s / Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 := by
        linear_combination (n : ℂ) * ((s / Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 * Complex.I_sq
      linear_combination h2 - h1
    rw [show (n : ℂ) * ((ddwPot z₀ / 2) * δ ^ 2) - (-(ddwPot z₀ / 2) * (s : ℂ) ^ 2) =
      (ddwPot z₀ / 2) * ((n : ℂ) * δ ^ 2 + (s : ℂ) ^ 2) by ring, hsq_eq, norm_mul]
    have hd2_half : ‖ddwPot z₀ / 2‖ ≤ 1 / 2 := by rw [norm_div, Complex.norm_ofNat]; linarith
    have hb1 : ‖(n : ℂ) * ((x n - z₀.re : ℝ) : ℂ) ^ 2‖ ≤ 1 / Real.sqrt (n : ℝ) := by
      rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hd := hx_dist n (by omega)
      have hsq1 : |x n - z₀.re| ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
      have h1 : (n : ℝ) * |x n - z₀.re| ^ 2 ≤ 1 / (n : ℝ) := by
        calc (n : ℝ) * |x n - z₀.re| ^ 2 ≤ (n : ℝ) * (1 / (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq1 hnp.le
          _ = 1 / (n : ℝ) := by field_simp [hnp.ne']
      exact h1.trans (div_le_div_of_nonneg_left zero_le_one hsqp (by
        have : (Real.sqrt (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hnp.le]; nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)]
        nlinarith [hsqp]))
    have hb2 : ‖(2 : ℂ) * ((n : ℂ) * ((x n - z₀.re : ℝ) : ℂ) * ((s / Real.sqrt (n : ℝ) : ℝ) : ℂ) * I)‖ ≤ 2 * |s| / Real.sqrt (n : ℝ) := by
      rw [norm_mul, Complex.norm_ofNat, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_div, abs_of_pos hsqp]
      have hd := mul_le_mul_of_nonneg_left (hx_dist n (by omega)) hnp.le
      rw [mul_one_div_cancel hnp.ne'] at hd
      have := mul_le_mul_of_nonneg_right hd (div_nonneg (abs_nonneg s) hsqp.le)
      rw [one_mul] at this; rw [mul_div_assoc]; linarith
    have htri := (norm_add_le _ _).trans (add_le_add hb1 hb2)
    have hbd := mul_le_mul hd2_half htri (norm_nonneg _) (by norm_num)
    have hnn : 0 ≤ (1 + 2 * |s|) / Real.sqrt (n : ℝ) := by positivity
    rw [← add_div] at hbd; linarith
  have hcubic : ‖(n : ℂ) * (wPot ζ - wPot z₀ - (ddwPot z₀ / 2) * δ ^ 2)‖ ≤ 2 * (1 + |s|) ^ 3 / Real.sqrt (n : ℝ) := by
    rw [norm_mul, Complex.norm_natCast]
    calc (n : ℝ) * ‖wPot ζ - wPot z₀ - (ddwPot z₀ / 2) * δ ^ 2‖
        ≤ (n : ℝ) * (2 * ((1 + |s|) / Real.sqrt (n : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left (htaylor.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hδ_le 3) (by norm_num))) hnp.le
      _ = 2 * (1 + |s|) ^ 3 / Real.sqrt (n : ℝ) := by
          rw [div_pow, show (Real.sqrt (n : ℝ)) ^ 3 = (Real.sqrt (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ) by ring,
            Real.sq_sqrt hnp.le]; field_simp [hnp.ne', hsqp.ne']
  rw [show (n : ℂ) * (wPot ζ - wPot z₀) - (-(ddwPot z₀ / 2) * (s : ℂ) ^ 2) =
    ((n : ℂ) * ((ddwPot z₀ / 2) * δ ^ 2) - (-(ddwPot z₀ / 2) * (s : ℂ) ^ 2)) +
      (n : ℂ) * (wPot ζ - wPot z₀ - (ddwPot z₀ / 2) * δ ^ 2) by ring]
  exact (norm_add_le _ _).trans (by rw [← div_eq_mul_inv, add_div]; linarith)

lemma exists_large_re_rot {θ : ℝ} {L₀ : ℂ} (hsin : (1 / 4 : ℝ) ≤ |Real.sin θ|) (n : ℕ) :
    ‖L₀‖ / 12 ≤ |(Complex.exp (I * (((n : ℝ) * θ : ℝ) : ℂ)) * L₀).re| ∨
    ‖L₀‖ / 12 ≤ |(Complex.exp (I * ((((n + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)) * L₀).re| := by
  set v : ℂ := Complex.exp (I * (((n : ℝ) * θ : ℝ) : ℂ)) * L₀
  have hv_norm : ‖v‖ = ‖L₀‖ := by
    dsimp only [v]; rw [norm_mul, Complex.norm_exp, show (I * (((n : ℝ) * θ : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
  have hv1 : Complex.exp (I * ((((n + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)) * L₀ = Complex.exp (I * (θ : ℂ)) * v := by
    dsimp only [v]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hrot : (Complex.exp (I * (θ : ℂ)) * v).re = Real.cos θ * v.re - Real.sin θ * v.im := by
    rw [mul_comm I (θ : ℂ), Complex.exp_mul_I]
    simp [Complex.mul_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him_bd : |Real.sin θ| * |v.im| ≤ |v.re| + |(Complex.exp (I * (θ : ℂ)) * v).re| := by
    rw [← abs_mul, show Real.sin θ * v.im = Real.cos θ * v.re - (Complex.exp (I * (θ : ℂ)) * v).re by linarith]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)
  have hnorm_sum : ‖v‖ ≤ |v.re| + |v.im| := by
    have : ‖v‖ ^ 2 ≤ (|v.re| + |v.im|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_abs v.re, sq_abs v.im, abs_nonneg v.re, abs_nonneg v.im]
    nlinarith [norm_nonneg v, abs_nonneg v.re, abs_nonneg v.im]
  have h1 : |Real.sin θ| * ‖v‖ ≤ 2 * |v.re| + |(Complex.exp (I * (θ : ℂ)) * v).re| := by
    have hsin1 : |Real.sin θ| * |v.re| ≤ |v.re| := mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)
    have := mul_le_mul_of_nonneg_left hnorm_sum (abs_nonneg (Real.sin θ))
    linarith
  have h2 : ‖L₀‖ / 4 ≤ |Real.sin θ| * ‖v‖ := by rw [hv_norm]; nlinarith [hsin, norm_nonneg L₀]
  rw [hv1]
  rcases le_total |v.re| |(Complex.exp (I * (θ : ℂ)) * v).re| with hle | hle
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

lemma norm_fn_le_dom {z₀ : ℂ} {x : ℕ → ℝ} {Cpref : ℝ}
    (hz₀_re : (234 / 10 : ℝ) ≤ z₀.re ∧ z₀.re ≤ 236 / 10)
    (hz₀_im : -4 ≤ z₀.im ∧ z₀.im ≤ -2) (hdw0 : dwPot z₀ = 0)
    (hx_dist : ∀ n : ℕ, 1 ≤ n → |x n - z₀.re| ≤ 1 / (n : ℝ))
    (hx_strip : ∀ n : ℕ, 50 ≤ n → (234 / 10 : ℝ) ≤ x n ∧ x n ≤ 236 / 10)
    (hCpref_pos : 0 < Cpref) (hCpref : ∀ ζ : ℂ, 234 / 10 ≤ ζ.re → ζ.re ≤ 236 / 10 → ‖pref ζ‖ ≤ Cpref)
    {n : ℕ} (hn : 50 ≤ n) (s : ℝ) :
    ‖Set.indicator (Set.Iic (-Real.sqrt (n : ℝ) * z₀.im))
        (fun s ↦ pref ((x n : ℂ) + ((z₀.im + s / Real.sqrt (n : ℝ) : ℝ) : ℂ) * I) *
          (1 + Complex.exp (-2 * I * (π : ℂ) * (n : ℂ) * ((x n : ℂ) + ((z₀.im + s / Real.sqrt (n : ℝ) : ℝ) : ℂ) * I))) *
          Complex.exp ((n : ℂ) * (wPot ((x n : ℂ) + ((z₀.im + s / Real.sqrt (n : ℝ) : ℝ) : ℂ) * I) - wPot z₀) +
            remTot n ((x n : ℂ) + ((z₀.im + s / Real.sqrt (n : ℝ) : ℝ) : ℂ) * I))) s‖ ≤
      (2 * Cpref * Real.exp 122) * (Real.exp (-(s ^ 2) / 280) + Real.exp (-|s| / 10)) := by
  set ζ : ℂ := (x n : ℂ) + ((z₀.im + s / Real.sqrt (n : ℝ) : ℝ) : ℂ) * I
  have hn1 : 1 ≤ n := by omega
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnp
  have hxs := hx_strip n hn
  have hζre : ζ.re = x n := by simp [ζ]
  by_cases hs : s ≤ -Real.sqrt (n : ℝ) * z₀.im
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hs)]
    change ‖pref ζ * (1 + Complex.exp (-2 * I * (π : ℂ) * (n : ℂ) * ζ)) *
        Complex.exp ((n : ℂ) * (wPot ζ - wPot z₀) + remTot n ζ)‖ ≤ _
    set y : ℝ := z₀.im + s / Real.sqrt (n : ℝ)
    have hy0 : y ≤ 0 := by
      have h1 : Real.sqrt (n : ℝ) * y = Real.sqrt (n : ℝ) * z₀.im + s := by dsimp only [y]; field_simp [hsqp.ne']
      exact nonpos_of_mul_nonpos_right (by linarith) hsqp
    have hp1 : ‖pref ζ‖ ≤ Cpref := hCpref _ (by rw [hζre]; exact hxs.1) (by rw [hζre]; exact hxs.2)
    have hp2 : ‖1 + Complex.exp (-2 * I * (π : ℂ) * (n : ℂ) * ζ)‖ ≤ 2 := by
      refine (norm_add_le _ _).trans (by rw [norm_one, Complex.norm_exp]; linarith [Real.exp_le_one_iff.mpr (show (-2 * I * (π : ℂ) * (n : ℂ) * ζ).re ≤ 0 by
        rw [show (-2 * I * (π : ℂ) * (n : ℂ) * ζ).re = 2 * π * (n : ℝ) * y by simp [ζ, y]]
        have : 0 ≤ 2 * π * (n : ℝ) := by positivity
        nlinarith [hy0])])
    have hre_dec : ((n : ℂ) * (wPot ζ - wPot z₀) + remTot n ζ).re ≤
        122 + if -37 ≤ y then -(s ^ 2 / 280) else -(|s| / 10) := by
      have hrem : (remTot n ζ).re ≤ 2 := by
        have := (Complex.re_le_norm _).trans (remTot_norm_le (ζ := ζ) hn1 (by rw [hζre]; exact hxs.1) (by rw [hζre]; exact hxs.2))
        have h50 : 96 / (n : ℝ) ≤ 2 := by rw [div_le_iff₀ hnp]; linarith [show (50 : ℝ) ≤ n by exact_mod_cast hn]
        linarith
      have hlip := wPot_horiz_lip (y := y) hxs.1 hxs.2 hz₀_re.1 hz₀_re.2
      have hlip_n : (n : ℝ) * |(wPot ζ - wPot ((z₀.re : ℂ) + (y : ℂ) * I)).re| ≤ 120 := by
        have := mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left (hx_dist n hn1) (by norm_num))) hnp.le
        field_simp [hnp.ne'] at this; linarith
      have hdec := wPot_vert_decay hz₀_re.1 hz₀_re.2 hz₀_im.1 hz₀_im.2 hdw0 hy0
      have hsp : (wPot ζ - wPot z₀).re =
          (wPot ζ - wPot ((z₀.re : ℂ) + (y : ℂ) * I)).re + (wPot ((z₀.re : ℂ) + (y : ℂ) * I) - wPot z₀).re := by
        simp [Complex.sub_re]
      have hre_mul : ((n : ℂ) * (wPot ζ - wPot z₀) + remTot n ζ).re =
          (n : ℝ) * (wPot ζ - wPot z₀).re + (remTot n ζ).re := by simp
      rw [hre_mul, hsp, mul_add]
      have hlip' : (n : ℝ) * (wPot ζ - wPot ((z₀.re : ℂ) + (y : ℂ) * I)).re ≤ 120 :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) hnp.le).trans hlip_n
      have hdy : y - z₀.im = s / Real.sqrt (n : ℝ) := by dsimp only [y]; ring
      split_ifs at hdec ⊢ with hy37
      · have hsq : (n : ℝ) * ((y - z₀.im) ^ 2 / 280) = s ^ 2 / 280 := by
          rw [hdy, div_pow, Real.sq_sqrt hnp.le]; field_simp [hnp.ne']
        have := mul_le_mul_of_nonneg_left hdec hnp.le; linarith
      · have habs : (n : ℝ) * (|y - z₀.im| / 10) = Real.sqrt (n : ℝ) * (|s| / 10) := by
          calc (n : ℝ) * (|y - z₀.im| / 10)
              = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * ((|s| / Real.sqrt (n : ℝ)) / 10) := by
                rw [Real.mul_self_sqrt hnp.le, hdy, abs_div, abs_of_pos hsqp]
            _ = Real.sqrt (n : ℝ) * (|s| / 10) := by field_simp [hsqp.ne']
        have h1sq : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hnp.le]; linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]
        have := mul_le_mul_of_nonneg_left hdec hnp.le
        nlinarith [abs_nonneg s]
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hexp_b : Real.exp ((n : ℂ) * (wPot ζ - wPot z₀) + remTot n ζ).re ≤
        Real.exp 122 * (Real.exp (-(s ^ 2) / 280) + Real.exp (-|s| / 10)) := by
      refine (Real.exp_le_exp.mpr hre_dec).trans ?_
      rw [Real.exp_add]; refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      split_ifs
      · rw [show -(s ^ 2 / 280) = -(s ^ 2) / 280 by ring]; linarith [Real.exp_pos (-|s| / 10)]
      · rw [show -(|s| / 10) = -|s| / 10 by ring]; linarith [Real.exp_pos (-(s ^ 2) / 280)]
    calc ‖pref ζ‖ * ‖1 + Complex.exp (-2 * I * (π : ℂ) * (n : ℂ) * ζ)‖ * Real.exp _
        ≤ Cpref * 2 * (Real.exp 122 * (Real.exp (-(s ^ 2) / 280) + Real.exp (-|s| / 10))) :=
          mul_le_mul (mul_le_mul hp1 hp2 (norm_nonneg _) hCpref_pos.le) hexp_b (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  · rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hs), norm_zero]; positivity

theorem asymp_and_nonvanish {F : ℕ → ℝ}
    (hF_vert : ∀ {n M : ℕ}, 1 ≤ n → M ≤ 27 * n →
      Integrable (fun y : ℝ ↦ G_n n ((M : ℂ) + 1 / 2 + y * I)) ∧
      ((F n : ℝ) : ℂ) = -(1 / (2 * (π : ℂ))) * ∫ y : ℝ, G_n n ((M : ℂ) + 1 / 2 + y * I)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, |F n| ≤ C * Real.exp (-227.4 * n) ∧ (F n ≠ 0 ∨ F (n + 1) ≠ 0) := by
  obtain ⟨z₀, hz₀_dist, hdw0, hw0_re, hw0_sin, hd2_re0, hd2_norm0⟩ := exists_saddle
  have hz₀_re : (234 / 10 : ℝ) ≤ z₀.re ∧ z₀.re ≤ 236 / 10 := by
    have hre := (Complex.abs_re_le_norm _).trans hz₀_dist
    have hzt : z284.re = 23479 / 1000 := by unfold z284; simp; norm_num
    simp only [Complex.sub_re, hzt] at hre; constructor <;> linarith [(abs_le.mp hre).1, (abs_le.mp hre).2]
  have hz₀_im : -4 ≤ z₀.im ∧ z₀.im ≤ -2 := by
    have him := (Complex.abs_im_le_norm _).trans hz₀_dist
    have hzt : z284.im = -33282 / 10000 := by unfold z284; simp; norm_num
    simp only [Complex.sub_im, hzt] at him; constructor <;> linarith [(abs_le.mp him).1, (abs_le.mp him).2]
  let M (n : ℕ) : ℕ := ⌊(n : ℝ) * z₀.re - 1 / 2⌋₊
  have hM_le : ∀ n : ℕ, M n ≤ 27 * n := fun n ↦ by
    refine Nat.floor_le_of_le ?_; push_cast; nlinarith [hz₀_re.2, Nat.cast_nonneg (α := ℝ) n]
  let x (n : ℕ) : ℝ := ((M n : ℝ) + 1 / 2) / (n : ℝ)
  have hx_dist : ∀ n : ℕ, 1 ≤ n → |x n - z₀.re| ≤ 1 / (n : ℝ) := fun n hn ↦ by
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnn : 0 ≤ (n : ℝ) * z₀.re - 1 / 2 := by nlinarith [hz₀_re.1, show (1 : ℝ) ≤ n by exact_mod_cast hn]
    have hfl1 : (M n : ℝ) ≤ (n : ℝ) * z₀.re - 1 / 2 := Nat.floor_le hnn
    have hfl2 : (n : ℝ) * z₀.re - 1 / 2 < (M n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiff : x n - z₀.re = ((M n : ℝ) + 1 / 2 - (n : ℝ) * z₀.re) / (n : ℝ) := by dsimp only [x]; field_simp [hnp.ne']
    rw [hdiff, abs_div, abs_of_pos hnp]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hnp.le
  have hx_strip : ∀ n : ℕ, 50 ≤ n → (234 / 10 : ℝ) ≤ x n ∧ x n ≤ 236 / 10 := fun n hn ↦ by
    have hd := hx_dist n (by omega)
    have hre := (Complex.abs_re_le_norm _).trans hz₀_dist
    have hzt : z284.re = 23479 / 1000 := by unfold z284; simp; norm_num
    simp only [Complex.sub_re, hzt] at hre
    have h50 : 1 / (n : ℝ) ≤ 1 / 50 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hn)
    constructor <;> linarith [(abs_le.mp hd).1, (abs_le.mp hd).2, (abs_le.mp hre).1, (abs_le.mp hre).2]
  have hF_half : ∀ n : ℕ, 1 ≤ n → F n = -(1 / π) * (∫ y in Set.Iic (0 : ℝ), G_n n ((M n : ℂ) + 1 / 2 + (y : ℂ) * I)).re := fun n hn ↦ by
    obtain ⟨hint, hFeq⟩ := hF_vert hn (hM_le n)
    have hsplit : ∫ y : ℝ, G_n n ((M n : ℂ) + 1 / 2 + (y : ℂ) * I) =
        (∫ y in Set.Iic (0 : ℝ), G_n n ((M n : ℂ) + 1 / 2 + (y : ℂ) * I)) +
        (∫ y in Set.Ioi (0 : ℝ), G_n n ((M n : ℂ) + 1 / 2 + (y : ℂ) * I)) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn,
        Set.Iic_union_Ioi, setIntegral_univ]
    have hconj_int : ∫ y in Set.Ioi (0 : ℝ), G_n n ((M n : ℂ) + 1 / 2 + (y : ℂ) * I) =
        starRingEnd ℂ (∫ y in Set.Iic (0 : ℝ), G_n n ((M n : ℂ) + 1 / 2 + (y : ℂ) * I)) := by
      have hneg : ∫ y in Set.Ioi (0 : ℝ), G_n n ((M n : ℂ) + 1 / 2 + (y : ℂ) * I) =
          ∫ y in Set.Iic (0 : ℝ), G_n n ((M n : ℂ) + 1 / 2 + ((-y : ℝ) : ℂ) * I) := by
        simpa using integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun y : ℝ ↦ G_n n ((M n : ℂ) + 1 / 2 + ((-y : ℝ) : ℂ) * I))
      rw [hneg]
      have heq : ∀ y : ℝ, G_n n ((M n : ℂ) + 1 / 2 + ((-y : ℝ) : ℂ) * I) =
          starRingEnd ℂ (G_n n ((M n : ℂ) + 1 / 2 + (y : ℂ) * I)) := fun y ↦ by
        rw [G_n_conj]; congr 1; simp [Complex.conj_ofReal, map_ofNat]
      simp_rw [heq]; exact integral_conj
    have hre_F := congrArg Complex.re hFeq
    simp only [Complex.ofReal_re, hsplit, hconj_int, Complex.add_conj] at hre_F
    generalize (∫ y in Set.Iic (0 : ℝ), G_n n ((M n : ℂ) + 1 / 2 + (y : ℂ) * I)).re = S at hre_F ⊢
    rw [show (-(1 / (2 * (π : ℂ))) * ((2 * S : ℝ) : ℂ)) = ((-(1 / π) * S : ℝ) : ℂ) by
      push_cast; field_simp [Real.pi_ne_zero]] at hre_F
    simpa using hre_F
  let ζn (n : ℕ) (s : ℝ) : ℂ := (x n : ℂ) + ((z₀.im + s / Real.sqrt (n : ℝ) : ℝ) : ℂ) * I
  let fn (n : ℕ) (s : ℝ) : ℂ :=
    Set.indicator (Set.Iic (-Real.sqrt (n : ℝ) * z₀.im))
      (fun s ↦ pref (ζn n s) * (1 + Complex.exp (-2 * I * (π : ℂ) * (n : ℂ) * ζn n s)) *
        Complex.exp ((n : ℂ) * (wPot (ζn n s) - wPot z₀) + remTot n (ζn n s))) s
  let J (n : ℕ) : ℂ := ∫ s : ℝ, fn n s
  have hζre : ∀ k s, (ζn k s).re = x k := fun k s ↦ by simp [ζn]
  have harg : ∀ {k : ℕ}, 1 ≤ k → ∀ s : ℝ,
      (M k : ℂ) + 1 / 2 + (((k : ℝ) * z₀.im + Real.sqrt (k : ℝ) * s : ℝ) : ℂ) * I = (k : ℂ) * ζn k s := by
    intro k hk s
    have hkp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsqp : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkp
    refine Complex.ext ?_ ?_
    · simp [ζn, x]; field_simp [hkp.ne']
    · simp [ζn, x]
      calc (k : ℝ) * z₀.im + Real.sqrt (k : ℝ) * s
          = (k : ℝ) * z₀.im + (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * (s / Real.sqrt (k : ℝ)) := by field_simp [hsqp.ne']
        _ = (k : ℝ) * (z₀.im + s / Real.sqrt (k : ℝ)) := by rw [Real.mul_self_sqrt hkp.le]; ring
  have hF_eq_J : ∀ n : ℕ, 50 ≤ n → F n = -(Real.sqrt (n : ℝ) / (π * (n : ℝ) ^ 7)) * Real.exp ((n : ℝ) * (wPot z₀).re) *
      (Complex.exp (I * (((n : ℝ) * (wPot z₀).im : ℝ) : ℂ)) * J n).re := fun n hn ↦ by
    have hn1 : 1 ≤ n := by omega
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsqp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnp
    have hxs := hx_strip n hn
    rw [hF_half n hn1, ← MeasureTheory.integral_indicator measurableSet_Iic]
    have hchg : ∫ y : ℝ, Set.indicator (Set.Iic (0 : ℝ)) (fun y ↦ G_n n ((M n : ℂ) + 1 / 2 + (y : ℂ) * I)) y =
        ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          ∫ s : ℝ, Set.indicator (Set.Iic (0 : ℝ)) (fun y ↦ G_n n ((M n : ℂ) + 1 / 2 + (y : ℂ) * I))
            ((n : ℝ) * z₀.im + Real.sqrt (n : ℝ) * s) := by
      have h1 := MeasureTheory.integral_add_left_eq_self (μ := volume)
        (fun y ↦ Set.indicator (Set.Iic (0 : ℝ)) (fun y ↦ G_n n ((M n : ℂ) + 1 / 2 + (y : ℂ) * I)) y) ((n : ℝ) * z₀.im)
      rw [← h1]
      have h2 := MeasureTheory.Measure.integral_comp_mul_left
        (fun s ↦ Set.indicator (Set.Iic (0 : ℝ)) (fun y ↦ G_n n ((M n : ℂ) + 1 / 2 + (y : ℂ) * I)) ((n : ℝ) * z₀.im + s))
        (a := Real.sqrt (n : ℝ))
      rw [abs_of_pos (inv_pos.mpr hsqp), Complex.real_smul, Complex.ofReal_inv] at h2
      have hne_sq : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsqp.ne'
      calc _ = ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * (((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹ * _) := by
            rw [← mul_assoc, mul_inv_cancel₀ hne_sq, one_mul]
        _ = _ := by rw [← h2]
    have hpt : ∀ s : ℝ, Set.indicator (Set.Iic (0 : ℝ)) (fun y ↦ G_n n ((M n : ℂ) + 1 / 2 + (y : ℂ) * I))
          ((n : ℝ) * z₀.im + Real.sqrt (n : ℝ) * s) =
        (((n : ℂ) ^ 7)⁻¹ * Complex.exp ((n : ℂ) * wPot z₀)) * fn n s := fun s ↦ by
      have hiff : (n : ℝ) * z₀.im + Real.sqrt (n : ℝ) * s ≤ 0 ↔ s ≤ -Real.sqrt (n : ℝ) * z₀.im := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnp.le
        constructor <;> intro h
        · exact le_of_mul_le_mul_left (by nlinarith) hsqp
        · have := mul_le_mul_of_nonneg_left h hsqp.le; nlinarith
      by_cases hs : s ≤ -Real.sqrt (n : ℝ) * z₀.im
      · have hy0 : (n : ℝ) * z₀.im + Real.sqrt (n : ℝ) * s ≤ 0 := hiff.mpr hs
        dsimp only [fn]
        rw [Set.indicator_of_mem (Set.mem_Iic.mpr hs), Set.indicator_of_mem (Set.mem_Iic.mpr hy0)]
        rw [harg hn1 s, G_n_stirling hn1 (by rw [hζre]; exact hxs.1) (by rw [hζre]; exact hxs.2)]
        rw [show Complex.exp ((n : ℂ) * wPot (ζn n s) + remTot n (ζn n s)) =
          Complex.exp ((n : ℂ) * wPot z₀) * Complex.exp ((n : ℂ) * (wPot (ζn n s) - wPot z₀) + remTot n (ζn n s)) by
          rw [← Complex.exp_add]; congr 1; ring]
        ring
      · have hy0 : ¬((n : ℝ) * z₀.im + Real.sqrt (n : ℝ) * s ≤ 0) := mt hiff.mp hs
        dsimp only [fn]; rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hs), Set.indicator_of_notMem (Set.mem_Iic.not.mpr hy0), mul_zero]
    rw [hchg]; simp_rw [hpt]; rw [MeasureTheory.integral_const_mul]
    have hexp_sp : Complex.exp ((n : ℂ) * wPot z₀) =
        ((Real.exp ((n : ℝ) * (wPot z₀).re) : ℝ) : ℂ) * Complex.exp (I * (((n : ℝ) * (wPot z₀).im : ℝ) : ℂ)) := by
      rw [ofReal_exp, ← Complex.exp_add]; congr 1
      conv_lhs => rw [← Complex.re_add_im (wPot z₀)]
      push_cast; ring
    rw [hexp_sp]
    have hre_pull : (((Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((((n : ℂ) ^ 7)⁻¹ *
          (((Real.exp ((n : ℝ) * (wPot z₀).re) : ℝ) : ℂ) * Complex.exp (I * (((n : ℝ) * (wPot z₀).im : ℝ) : ℂ)))) * J n)).re =
        (Real.sqrt (n : ℝ) / (n : ℝ) ^ 7 * Real.exp ((n : ℝ) * (wPot z₀).re)) *
          (Complex.exp (I * (((n : ℝ) * (wPot z₀).im : ℝ) : ℂ)) * J n).re := by
      have heq : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((((n : ℂ) ^ 7)⁻¹ *
            (((Real.exp ((n : ℝ) * (wPot z₀).re) : ℝ) : ℂ) * Complex.exp (I * (((n : ℝ) * (wPot z₀).im : ℝ) : ℂ)))) * J n) =
          (((Real.sqrt (n : ℝ) / (n : ℝ) ^ 7 * Real.exp ((n : ℝ) * (wPot z₀).re) : ℝ) : ℂ)) *
            (Complex.exp (I * (((n : ℝ) * (wPot z₀).im : ℝ) : ℂ)) * J n) := by
        push_cast; rw [div_eq_mul_inv]; ring
      rw [heq, Complex.re_ofReal_mul]
    rw [hre_pull]; ring
  obtain ⟨Cpref, hCpref_pos, hCpref⟩ := pref_norm_le
  set Cdom : ℝ := 2 * Cpref * Real.exp 122
  have hdom : ∀ n : ℕ, 50 ≤ n → ∀ s : ℝ, ‖fn n s‖ ≤ Cdom * (Real.exp (-(s ^ 2) / 280) + Real.exp (-|s| / 10)) := fun n hn s ↦
    norm_fn_le_dom hz₀_re hz₀_im hdw0 hx_dist hx_strip hCpref_pos hCpref hn s
  let fLim (s : ℝ) : ℂ := pref z₀ * Complex.exp (-(ddwPot z₀ / 2) * (s : ℂ) ^ 2)
  have hpt_lim : ∀ s : ℝ, Tendsto (fun n : ℕ ↦ fn n s) atTop (𝓝 (fLim s)) := fun s ↦ by
    have hinv_n : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hinv_sq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hζ_lim : Tendsto (fun n : ℕ ↦ ζn n s) atTop (𝓝 z₀) := by
      have hx_lim : Tendsto x atTop (𝓝 z₀.re) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv_n
        filter_upwards [eventually_ge_atTop 1] with n hn; simpa [Real.norm_eq_abs] using hx_dist n hn
      have hy_lim : Tendsto (fun n : ℕ ↦ z₀.im + s / Real.sqrt (n : ℝ)) atTop (𝓝 z₀.im) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.add ((hinv_sq.const_mul s).congr fun n ↦ by ring)
      simpa [ζn, Complex.re_add_im z₀] using
        (Complex.continuous_ofReal.tendsto _ |>.comp hx_lim).add
          ((Complex.continuous_ofReal.tendsto _ |>.comp hy_lim).mul (tendsto_const_nhds (x := I)))
    have hp_lim : Tendsto (fun n : ℕ ↦ pref (ζn n s)) atTop (𝓝 (pref z₀)) :=
      (pref_continuousAt (by linarith [hz₀_re.1]) (by linarith [hz₀_re.2])).tendsto.comp hζ_lim
    have hcos_lim : Tendsto (fun n : ℕ ↦ 1 + Complex.exp (-2 * I * (π : ℂ) * (n : ℂ) * ζn n s)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ Complex.exp (-2 * I * (π : ℂ) * (n : ℂ) * ζn n s)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0) |>.comp tendsto_natCast_atTop_atTop))
        obtain ⟨N0, hN0⟩ := exists_nat_gt (|s| ^ 2)
        filter_upwards [eventually_ge_atTop (max N0 1)] with n hn
        have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hsq : |s| < Real.sqrt (n : ℝ) := by
          rw [Real.lt_sqrt (abs_nonneg s)]
          exact hN0.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
        have hy_le : z₀.im + s / Real.sqrt (n : ℝ) ≤ -1 := by
          have : |s / Real.sqrt (n : ℝ)| ≤ 1 := by rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hnp), div_le_one (Real.sqrt_pos.mpr hnp)]; linarith
          linarith [(abs_le.mp this).2, hz₀_im.2]
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        simp only [Function.comp_apply, id_eq]
        rw [show (-2 * I * (π : ℂ) * (n : ℂ) * ζn n s).re = 2 * π * (n : ℝ) * (z₀.im + s / Real.sqrt (n : ℝ)) by simp [ζn]]
        have h1 : 2 * π * (n : ℝ) * (z₀.im + s / Real.sqrt (n : ℝ)) ≤ 2 * π * (n : ℝ) * (-1) :=
          mul_le_mul_of_nonneg_left hy_le (by positivity)
        nlinarith [Real.pi_gt_three]
      simpa using tendsto_const_nhds.add h0
    have hrem_lim : Tendsto (fun n : ℕ ↦ remTot n (ζn n s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using hinv_n.const_mul 96)
      filter_upwards [eventually_ge_atTop 50] with n hn
      have hxs := hx_strip n hn
      simpa [div_eq_mul_inv] using remTot_norm_le (by omega) (by rw [hζre]; exact hxs.1) (by rw [hζre]; exact hxs.2)
    have hquad_lim : Tendsto (fun n : ℕ ↦ (n : ℂ) * (wPot (ζn n s) - wPot z₀)) atTop (𝓝 (-(ddwPot z₀ / 2) * (s : ℂ) ^ 2)) :=
      tendsto_quad_saddle s hz₀_re hdw0 hd2_norm0 hx_dist
    have hprod_lim := (hp_lim.mul hcos_lim).mul ((Complex.continuous_exp.tendsto _).comp (by simpa using hquad_lim.add hrem_lim))
    simp only [mul_one, ← neg_mul] at hprod_lim
    refine hprod_lim.congr' ?_
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((max s 0) ^ 2)
    filter_upwards [eventually_ge_atTop (max N0 1)] with n hn
    have hsq : max s 0 ≤ Real.sqrt (n : ℝ) := by
      have : (max s 0) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]
        exact (hN0.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))).le
      nlinarith [le_max_right s 0, Real.sqrt_nonneg (n : ℝ)]
    have hs_in : s ≤ -Real.sqrt (n : ℝ) * z₀.im := by nlinarith [le_max_left s 0, hz₀_im.2, Real.sqrt_nonneg (n : ℝ)]
    dsimp only [fn]; rw [Set.indicator_of_mem (Set.mem_Iic.mpr hs_in)]; rfl
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fn (n + 50)) volume := fun n ↦ by
    set m : ℕ := n + 50
    have hm1 : 1 ≤ m := by omega
    have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hsqp : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmp
    have hms := hx_strip m (by omega)
    have hint_shift : Integrable (fun s : ℝ ↦ Set.indicator (Set.Iic (0 : ℝ))
        (fun y ↦ G_n m ((M m : ℂ) + 1 / 2 + (y : ℂ) * I)) ((m : ℝ) * z₀.im + Real.sqrt (m : ℝ) * s)) :=
      (((hF_vert hm1 (hM_le m)).1.indicator measurableSet_Iic).comp_add_left ((m : ℝ) * z₀.im)).comp_mul_left' hsqp.ne'
    set c : ℂ := ((m : ℂ) ^ 7)⁻¹ * Complex.exp ((m : ℂ) * wPot z₀)
    have hc_ne : c ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 7 (Nat.cast_ne_zero.mpr (by omega)))) (Complex.exp_ne_zero _)
    have hpt_eq : ∀ s : ℝ, fn m s = c⁻¹ * Set.indicator (Set.Iic (0 : ℝ))
        (fun y ↦ G_n m ((M m : ℂ) + 1 / 2 + (y : ℂ) * I)) ((m : ℝ) * z₀.im + Real.sqrt (m : ℝ) * s) := fun s ↦ by
      have hiff : (m : ℝ) * z₀.im + Real.sqrt (m : ℝ) * s ≤ 0 ↔ s ≤ -Real.sqrt (m : ℝ) * z₀.im := by
        have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hmp.le
        constructor <;> intro h
        · exact le_of_mul_le_mul_left (by nlinarith) hsqp
        · have := mul_le_mul_of_nonneg_left h hsqp.le; nlinarith
      by_cases hs : s ≤ -Real.sqrt (m : ℝ) * z₀.im
      · have hy0 := hiff.mpr hs
        dsimp only [fn]; rw [Set.indicator_of_mem (Set.mem_Iic.mpr hs), Set.indicator_of_mem (Set.mem_Iic.mpr hy0)]
        rw [harg hm1 s, G_n_stirling hm1 (by rw [hζre]; exact hms.1) (by rw [hζre]; exact hms.2),
          show Complex.exp ((m : ℂ) * wPot (ζn m s) + remTot m (ζn m s)) =
            Complex.exp ((m : ℂ) * wPot z₀) * Complex.exp ((m : ℂ) * (wPot (ζn m s) - wPot z₀) + remTot m (ζn m s)) by
            rw [← Complex.exp_add]; congr 1; ring]
        rw [show ((m : ℂ) ^ 7)⁻¹ * pref (ζn m s) * (1 + Complex.exp (-2 * I * (π : ℂ) * (m : ℂ) * ζn m s)) *
            (Complex.exp ((m : ℂ) * wPot z₀) * Complex.exp ((m : ℂ) * (wPot (ζn m s) - wPot z₀) + remTot m (ζn m s))) =
          c * (pref (ζn m s) * (1 + Complex.exp (-2 * I * (π : ℂ) * (m : ℂ) * ζn m s)) *
            Complex.exp ((m : ℂ) * (wPot (ζn m s) - wPot z₀) + remTot m (ζn m s))) by dsimp only [c]; ring,
          ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
      · have hy0 := mt hiff.mp hs
        dsimp only [fn]; rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hs), Set.indicator_of_notMem (Set.mem_Iic.not.mpr hy0), mul_zero]
    exact (hint_shift.const_mul c⁻¹).aestronglyMeasurable.congr (Eventually.of_forall fun s ↦ (hpt_eq s).symm)
  have hJ_lim : Tendsto J atTop (𝓝 (∫ s : ℝ, fLim s)) := by
    rw [← tendsto_add_atTop_iff_nat 50]
    exact tendsto_integral_of_dominated_convergence (fun s ↦ Cdom * (Real.exp (-(s ^ 2) / 280) + Real.exp (-|s| / 10)))
      hmeas (integrable_dom Cdom) (fun n ↦ Eventually.of_forall fun s ↦ hdom (n + 50) (by omega) s)
      (Eventually.of_forall fun s ↦ (hpt_lim s).comp (tendsto_add_atTop_nat 50))
  set L₀ : ℂ := ∫ s : ℝ, fLim s
  have hL0_eq : L₀ = pref z₀ * (((π : ℂ) / (ddwPot z₀ / 2)) ^ (1 / 2 : ℂ)) := by
    dsimp only [L₀, fLim]; rw [integral_const_mul]; congr 1
    exact integral_gaussian_complex (by rw [Complex.div_ofNat_re]; linarith)
  have hL0_ne : L₀ ≠ 0 := by
    rw [hL0_eq]
    refine mul_ne_zero (pref_ne_zero (by linarith [hz₀_re.1])) ?_
    have hdiv : (π : ℂ) / (ddwPot z₀ / 2) ≠ 0 :=
      div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (ne_zero_of_re_pos (by rw [Complex.div_ofNat_re]; linarith))
    rw [Complex.cpow_def_of_ne_zero hdiv]; exact Complex.exp_ne_zero _
  have hL0_pos : 0 < ‖L₀‖ := norm_pos_iff.mpr hL0_ne
  refine ⟨‖L₀‖ + 1, by positivity, ?_⟩
  have hJ_close : ∀ᶠ n : ℕ in atTop, ‖J n - L₀‖ < min 1 (‖L₀‖ / 24) := by
    have := (Metric.tendsto_atTop.mp hJ_lim) (min 1 (‖L₀‖ / 24)) (lt_min zero_lt_one (by positivity))
    obtain ⟨N0, hN0⟩ := this
    filter_upwards [eventually_ge_atTop N0] with n hn; simpa [dist_eq_norm] using hN0 n hn
  filter_upwards [eventually_ge_atTop 50, hJ_close, (tendsto_add_atTop_nat 1).eventually hJ_close] with n hn hJn hJn1
  constructor
  · rw [hF_eq_J n hn, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
    have hpref1 : Real.sqrt (n : ℝ) / (π * (n : ℝ) ^ 7) ≤ 1 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have : (Real.sqrt (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; nlinarith
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      exact (div_le_one (by positivity)).mpr (hsq.trans (by nlinarith [le_self_pow₀ hn1 (by decide : 7 ≠ 0), Real.two_le_pi]))
    have hre1 : |(Complex.exp (I * (((n : ℝ) * (wPot z₀).im : ℝ) : ℂ)) * J n).re| ≤ ‖L₀‖ + 1 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_exp, show (I * (((n : ℝ) * (wPot z₀).im : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
      have := norm_sub_norm_le (J n) L₀; linarith [hJn.trans_le (min_le_left _ _)]
    have hexp_le : Real.exp ((n : ℝ) * (wPot z₀).re) ≤ Real.exp (-227.4 * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    calc Real.sqrt (n : ℝ) / (π * (n : ℝ) ^ 7) * Real.exp ((n : ℝ) * (wPot z₀).re) * _
        ≤ 1 * Real.exp (-227.4 * (n : ℝ)) * (‖L₀‖ + 1) :=
          mul_le_mul (mul_le_mul hpref1 hexp_le (Real.exp_pos _).le zero_le_one) hre1 (abs_nonneg _) (by positivity)
      _ = (‖L₀‖ + 1) * Real.exp (-227.4 * (n : ℝ)) := by ring
  · set θ : ℝ := (wPot z₀).im
    have hnz_of : ∀ m : ℕ, 50 ≤ m → ‖J m - L₀‖ < ‖L₀‖ / 24 →
        ‖L₀‖ / 12 ≤ |(Complex.exp (I * (((m : ℝ) * θ : ℝ) : ℂ)) * L₀).re| → F m ≠ 0 := fun m hm hJm hbig ↦ by
      rw [hF_eq_J m hm]
      have hdiff : |(Complex.exp (I * (((m : ℝ) * θ : ℝ) : ℂ)) * J m).re -
          (Complex.exp (I * (((m : ℝ) * θ : ℝ) : ℂ)) * L₀).re| < ‖L₀‖ / 24 := by
        rw [← Complex.sub_re, ← mul_sub]
        refine (Complex.abs_re_le_norm _).trans_lt ?_
        rw [norm_mul, Complex.norm_exp, show (I * (((m : ℝ) * θ : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
        exact hJm
      have hre_ne : (Complex.exp (I * (((m : ℝ) * θ : ℝ) : ℂ)) * J m).re ≠ 0 := fun h0 ↦ by
        rw [h0, zero_sub, abs_neg] at hdiff; linarith
      refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
        (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 7 (Nat.cast_ne_zero.mpr (by omega)))))) (Real.exp_pos _).ne') hre_ne
    rcases exists_large_re_rot (L₀ := L₀) hw0_sin n with h1 | h2
    · exact Or.inl (hnz_of n hn (hJn.trans_le (min_le_right _ _)) h1)
    · exact Or.inr (hnz_of (n + 1) (by omega) (hJn1.trans_le (min_le_right _ _)) h2)

end Sec5

/- Section 6: Final assembly of Zudilin's irrationality theorem -/

theorem exists_irrational_of_five_seven_nine_eleven :
    type_of% @RiemannZetaValues.exists_irrational_of_five_seven_nine_eleven := by
  by_contra hne
  have hnot_irr : ∀ k : ℕ, (k : ℂ) ∈ ({5, 7, 9, 11} : Set ℂ) → 2 ≤ k →
      ¬ Irrational (riemannZeta (k : ℂ)).re := fun k hk hk2 hirr ↦
    hne ⟨(k : ℂ), hk, (riemannZeta (k : ℂ)).re, hirr, by rw [Sec4.zeta_real_eq_tsum hk2, Complex.ofReal_re]⟩
  have hrat : ∀ x : ℝ, ¬ Irrational x → ∃ q : ℚ, (q : ℝ) = x := fun x hx ↦ by
    unfold Irrational at hx; push Not at hx; exact hx
  obtain ⟨q5, hq5⟩ := hrat _ (hnot_irr 5 (by simp) (by omega))
  obtain ⟨q7, hq7⟩ := hrat _ (hnot_irr 7 (by simp) (by omega))
  obtain ⟨q9, hq9⟩ := hrat _ (hnot_irr 9 (by simp) (by omega))
  obtain ⟨q11, hq11⟩ := hrat _ (hnot_irr 11 (by simp) (by omega))
  norm_num at hq5 hq7 hq9 hq11
  let Q : ℕ := q5.den * q7.den * q9.den * q11.den
  have hQ_pos : 0 < Q := by
    have := q5.den_pos; have := q7.den_pos; have := q9.den_pos; have := q11.den_pos; positivity
  have hQ_mul : ∀ q : ℚ, q.den ∣ Q → ∃ m : ℤ, (Q : ℝ) * (q : ℝ) = (m : ℝ) := fun q ⟨c, hc⟩ ↦ by
    refine ⟨(c : ℤ) * q.num, ?_⟩
    have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
    have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    rw [hc, hq]; push_cast; field_simp [hden]
  obtain ⟨m5, hm5⟩ := hQ_mul q5 ⟨q7.den * q9.den * q11.den, by dsimp only [Q]; ring⟩
  obtain ⟨m7, hm7⟩ := hQ_mul q7 ⟨q5.den * q9.den * q11.den, by dsimp only [Q]; ring⟩
  obtain ⟨m9, hm9⟩ := hQ_mul q9 ⟨q5.den * q7.den * q11.den, by dsimp only [Q]; ring⟩
  obtain ⟨m11, hm11⟩ := hQ_mul q11 ⟨q5.den * q7.den * q9.den, by dsimp only [Q]; ring⟩
  have hphi_eq : ∀ x y : ℝ, Sec2.phi0 x y = Sec4.phi0 x y := fun x y ↦ by
    unfold Sec2.phi0 Sec4.phi0; ring
  have hG_eq : ∀ n z, Sec4.G_n n z = Sec5.G_n n z := fun n z ↦ by
    unfold Sec4.G_n Sec5.G_n; rw [show Sec4.C_n n = Sec5.C_n n from rfl]; ring
  have hF_vert : ∀ {n M : ℕ}, 1 ≤ n → M ≤ 27 * n →
      MeasureTheory.Integrable (fun y : ℝ ↦ Sec5.G_n n ((M : ℂ) + 1 / 2 + y * Complex.I)) ∧
      ((Sec4.F_n n : ℝ) : ℂ) = -(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, Sec5.G_n n ((M : ℂ) + 1 / 2 + y * Complex.I) := by
    intro n M hn hM
    simpa [hG_eq] using Sec4.F_n_contour
      (fun i hi M m hm ↦ Sec3.vertical_cot_integral (fun ha hb hc hd hf ↦ Sec1.rectInt_div_sub_Icc ha hb hc hd hf) i hi M m hm)
      hn hM
  obtain ⟨C, hC_pos, hF_asymp⟩ := Sec5.asymp_and_nonvanish hF_vert
  have hpsi_ev : ∀ᶠ x : ℝ in Filter.atTop, Chebyshev.psi x ≤ (1 + 1 / 10000 : ℝ) * x := by
    filter_upwards [Sec1.tendsto_psi_div.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 1 + 1 / 10000)),
      Filter.eventually_gt_atTop (0 : ℝ)] with x hx hx0
    exact (div_le_iff₀ hx0).mp hx.le
  have hpsi_mul : ∀ c : ℕ, 0 < c → ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (Nat.lcmUpto (c * n) : ℝ) ≤ (1 + 1 / 10000 : ℝ) * ((c : ℝ) * (n : ℝ)) := fun c hc ↦ by
    have ht : Filter.Tendsto (fun n : ℕ ↦ ((c * n : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      (Filter.Tendsto.const_mul_atTop (Nat.cast_pos.mpr hc) tendsto_natCast_atTop_atTop).congr fun n ↦ by push_cast; rfl
    filter_upwards [ht.eventually hpsi_ev] with n hn
    rw [← Chebyshev.psi_eq_log_lcmUpto]; simpa [Nat.cast_mul] using hn
  have hlog_DB : ∀ᶠ n : ℕ in Filter.atTop, Real.log (Sec4.D_B n : ℝ) ≤ (40305 / 100 : ℝ) * (n : ℝ) := by
    filter_upwards [hpsi_mul 35 (by omega), hpsi_mul 34 (by omega), hpsi_mul 33 (by omega)] with n h35 h34 h33
    have h35p : (Nat.lcmUpto (35 * n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_pos _).ne'
    have h34p : (Nat.lcmUpto (34 * n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_pos _).ne'
    have h33p : (Nat.lcmUpto (33 * n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_pos _).ne'
    have hlog_eq : Real.log (Sec4.D_B n : ℝ) =
        3 * Real.log (Nat.lcmUpto (35 * n) : ℝ) + Real.log (Nat.lcmUpto (34 * n) : ℝ) +
          8 * Real.log (Nat.lcmUpto (33 * n) : ℝ) := by
      unfold Sec4.D_B; push_cast
      rw [Real.log_mul (mul_ne_zero (pow_ne_zero 3 h35p) h34p) (pow_ne_zero 8 h33p),
        Real.log_mul (pow_ne_zero 3 h35p) h34p, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hlog_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsmall_exp : ∀ᶠ n : ℕ in Filter.atTop, (Q : ℝ) * C * Real.exp (-(35 / 100 : ℝ) * (n : ℝ)) < 1 := by
    have ht1 : Filter.Tendsto (fun n : ℕ ↦ -(35 / 100 : ℝ) * (n : ℝ)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_natCast_atTop_atTop
    have ht2 : Filter.Tendsto (fun n : ℕ ↦ (Q : ℝ) * C * Real.exp (-(35 / 100 : ℝ) * (n : ℝ))) Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp ht1).const_mul ((Q : ℝ) * C)
    exact ht2.eventually (gt_mem_nhds zero_lt_one)
  have hzero : ∀ᶠ n : ℕ in Filter.atTop, Sec4.F_n n = 0 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hlog_DB,
      Sec2.eventually_176_le_log_Phi Sec1.tendsto_theta_div, hF_asymp, hsmall_exp] with n hn hDB ⟨e, he, hPhi_sum⟩ hF hexp
    by_contra hFn
    set Φ : ℕ := ∏ p ∈ (Finset.Icc 1 (33 * n)).filter Nat.Prime, p ^ e p
    have hPhi_pos : 0 < Φ := Finset.prod_pos fun p hp ↦ pow_pos (Finset.mem_filter.mp hp).2.pos _
    obtain ⟨a0, a5, a7, a9, a11, hlin⟩ := Sec4.linear_form_int hn (fun p hp ↦ by
      obtain ⟨h1, h2, h3⟩ := he p hp; exact ⟨h1, h2, fun y ↦ by rw [← hphi_eq]; exact h3 y⟩)
    let K : ℤ := a5 * m5 + a7 * m7 + a9 * m9 + a11 * m11 - (Q : ℤ) * a0
    have hK_eq : (Q : ℝ) * ((Sec4.D_B n : ℝ) / (Φ : ℝ)) * Sec4.F_n n = (K : ℝ) := by
      rw [mul_assoc, hlin, ← hq5, ← hq7, ← hq9, ← hq11]; dsimp only [K]; push_cast
      linear_combination (a5 : ℝ) * hm5 + (a7 : ℝ) * hm7 + (a9 : ℝ) * hm9 + (a11 : ℝ) * hm11
    have hK_ne : K ≠ 0 := fun h0 ↦ by
      have hKr : (K : ℝ) = 0 := by exact_mod_cast h0
      rw [hKr] at hK_eq
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hQ_pos.ne')
        (div_ne_zero (Nat.cast_ne_zero.mpr (Sec4.D_B_pos n).ne') (Nat.cast_ne_zero.mpr hPhi_pos.ne'))) hFn hK_eq
    have hone_le : (1 : ℝ) ≤ (Q : ℝ) * ((Sec4.D_B n : ℝ) / (Φ : ℝ)) * |Sec4.F_n n| := by
      have hK_abs : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK_ne
      rwa [← hK_eq, abs_mul, abs_mul, abs_of_pos (Nat.cast_pos.mpr hQ_pos),
        abs_of_pos (div_pos (Nat.cast_pos.mpr (Sec4.D_B_pos n)) (Nat.cast_pos.mpr hPhi_pos))] at hK_abs
    have hlog_Phi : (176 : ℝ) * (n : ℝ) ≤ Real.log (Φ : ℝ) := by
      have hlog_eq : Real.log (Φ : ℝ) = ∑ p ∈ (Finset.Icc 1 (33 * n)).filter Nat.Prime, (e p : ℝ) * Real.log (p : ℝ) := by
        dsimp only [Φ]
        rw [Nat.cast_prod, Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr (pow_pos (Finset.mem_filter.mp hp).2.pos _).ne']
        exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]
      rw [hlog_eq]; exact hPhi_sum
    have hratio : (Sec4.D_B n : ℝ) / (Φ : ℝ) ≤ Real.exp ((22705 / 100 : ℝ) * (n : ℝ)) := by
      rw [← Real.exp_log (Nat.cast_pos.mpr (Sec4.D_B_pos n)), ← Real.exp_log (Nat.cast_pos.mpr hPhi_pos), ← Real.exp_sub]
      exact Real.exp_le_exp.mpr (by linarith)
    have hlt : (Q : ℝ) * ((Sec4.D_B n : ℝ) / (Φ : ℝ)) * |Sec4.F_n n| < 1 := by
      calc (Q : ℝ) * ((Sec4.D_B n : ℝ) / (Φ : ℝ)) * |Sec4.F_n n|
          ≤ (Q : ℝ) * Real.exp ((22705 / 100 : ℝ) * (n : ℝ)) * (C * Real.exp (-227.4 * (n : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg Q)) hF.1 (abs_nonneg _) (by positivity)
        _ = (Q : ℝ) * C * (Real.exp ((22705 / 100 : ℝ) * (n : ℝ)) * Real.exp (-227.4 * (n : ℝ))) := by ring
        _ = (Q : ℝ) * C * Real.exp (-(35 / 100 : ℝ) * (n : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
        _ < 1 := hexp
    linarith
  have hzero_succ : ∀ᶠ n : ℕ in Filter.atTop, Sec4.F_n (n + 1) = 0 :=
    (Filter.tendsto_add_atTop_nat 1).eventually hzero
  obtain ⟨n, h0, h1, _, hne_or⟩ := (hzero.and (hzero_succ.and hF_asymp)).exists
  exact hne_or.elim (fun h ↦ h h0) (fun h ↦ h h1)

end OMA_Zudilin

theorem OMA.solution : type_of% @RiemannZetaValues.exists_irrational_of_five_seven_nine_eleven :=
  OMA_Zudilin.exists_irrational_of_five_seven_nine_eleven
