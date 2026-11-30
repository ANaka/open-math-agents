import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Absolute convergence of the L-series of any rational elliptic curve on `Re s > 3/2`,
proved via Stepanov's polynomial method (giving `|a_p| ≤ 51 √p` for primes `p ≥ 2500`). -/

namespace OMA.WeakBSDH4

open Polynomial

/- Part 1: Stepanov's polynomial method over `ZMod p` -/

lemma mul_derivative_pow {R : Type*} [CommRing R] (f : R[X]) :
    ∀ n : ℕ, f * derivative (f ^ n) = C (n : R) * derivative f * f ^ n
  | 0 => by simp
  | n + 1 => by
      rw [derivative_pow, Nat.cast_succ, C_add, C_1]
      simp only [Nat.add_sub_cancel]
      ring

lemma derivative_X_pow_mul_char {p : ℕ} [Fact p.Prime] (b : ℕ) :
    derivative ((X : (ZMod p)[X]) ^ (b * p)) = 0 := by
  rw [derivative_X_pow, Nat.cast_mul, ZMod.natCast_self, mul_zero, C_0, zero_mul]

lemma iterate_derivative_comp_X_add_C {R : Type*} [CommRing R] (a : R) :
    ∀ (j : ℕ) (Q : R[X]), derivative^[j] (Q.comp (X + C a)) = (derivative^[j] Q).comp (X + C a)
  | 0, _ => rfl
  | j + 1, Q => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        iterate_derivative_comp_X_add_C a j Q, derivative_comp]
      simp

lemma pow_X_sub_C_dvd_of_iterate_derivative_eval_zero {p : ℕ} [Fact p.Prime]
    {Q : (ZMod p)[X]} {x : ZMod p} {M : ℕ} (hMp : M ≤ p)
    (h : ∀ j < M, (derivative^[j] Q).eval x = 0) :
    (X - C x) ^ M ∣ Q := by
  let P := Q.comp (X + C x)
  have hXdvd : X ^ M ∣ P := by
    rw [X_pow_dvd_iff]
    intro j hj
    have hj0 : (derivative^[j] P).eval 0 = 0 := by
      rw [iterate_derivative_comp_X_add_C, eval_comp]
      simpa using h j hj
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul] at hj0
    have hfac : ((j.factorial : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hle := (Fact.out : p.Prime).dvd_factorial.mp hdvd
      omega
    exact (mul_eq_zero.mp hj0).resolve_left hfac
  obtain ⟨R, hR⟩ := hXdvd
  refine ⟨R.comp (X - C x), ?_⟩
  have hcomp := congrArg (fun g : (ZMod p)[X] => g.comp (X - C x)) hR
  simp only [P, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, mul_comp,
    pow_comp] at hcomp
  exact hcomp

noncomputable def stepPoly {R : Type*} [CommRing R] (f : R[X]) (c : ℕ → R) :
    ℕ → R[X] →ₗ[R] R[X]
  | 0 => LinearMap.id
  | j + 1 => ((LinearMap.mulLeft R f).comp (Polynomial.derivative (R := R)) +
      LinearMap.mulLeft R (C (c j) * derivative f)).comp (stepPoly f c j)

lemma natDegree_stepPoly_lt {R : Type*} [CommRing R] (f : R[X]) (hfd : f.natDegree = 3)
    (c : ℕ → R) {g : R[X]} {A : ℕ} (hg : g.natDegree < A) :
    ∀ j : ℕ, (stepPoly f c j g).natDegree < A + 2 * j
  | 0 => by simpa [stepPoly] using hg
  | j + 1 => by
      have ih := natDegree_stepPoly_lt f hfd c hg j
      set h := stepPoly f c j g
      change (f * derivative h + C (c j) * derivative f * h).natDegree < A + 2 * (j + 1)
      have hdf : (derivative f).natDegree ≤ 2 := by have := natDegree_derivative_le f; omega
      have h1 : (f * derivative h).natDegree < A + 2 * (j + 1) := by
        by_cases hdh : derivative h = 0
        · rw [hdh, mul_zero, natDegree_zero]; omega
        · have hhd : (derivative h).natDegree ≤ h.natDegree - 1 := natDegree_derivative_le h
          have hpos : 0 < h.natDegree := by
            by_contra h0; push Not at h0
            rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp h0), derivative_C] at hdh
            exact hdh rfl
          have hmul := natDegree_mul_le (p := f) (q := derivative h)
          omega
      have h2 : (C (c j) * derivative f * h).natDegree < A + 2 * (j + 1) := by
        have hmul1 := natDegree_mul_le (p := C (c j) * derivative f) (q := h)
        have hmul2 := natDegree_mul_le (p := C (c j)) (q := derivative f)
        rw [natDegree_C, zero_add] at hmul2
        omega
      exact (natDegree_add_le _ _).trans_lt (max_lt h1 h2)

lemma stepanov_bound {p : ℕ} [Fact p.Prime] (hp : 2500 ≤ p)
    (f : (ZMod p)[X]) (hfM : f.Monic) (hfd : f.natDegree = 3)
    (ε : ZMod p) (hε : ε ^ 2 = 1) :
    2 * (Finset.univ.filter (fun x : ZMod p => f.eval x ^ ((p - 1) / 2) = ε)).card ≤
      p + 50 * Nat.sqrt p := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
  let q : ℕ := (p - 1) / 2
  have h2q : 2 * q = p - 1 := by omega
  let K : ℕ := Nat.sqrt p
  have hK_ge : 50 ≤ K := Nat.le_sqrt.mpr (by omega)
  have hK_sq : K ^ 2 ≤ p := by simpa [sq] using Nat.sqrt_le p
  have hK_lt : p < (K + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt p
  let A : ℕ := p / 4
  let B : ℕ := K
  let M : ℕ := 2 * K - 44
  have hM_pos : 0 < M := by omega
  have hM_le_p : M ≤ p := by have : M ≤ 2 * K := Nat.sub_le _ _; nlinarith
  have hA_pos : 0 < A := by omega
  have hdim : M * (A + 2 * M + B) < 2 * A * B := by
    have h4A : p ≤ 4 * A + 3 := by omega
    have hM2 : M + 44 = 2 * K := by omega
    have hB : B = K := rfl
    nlinarith
  let V := (Fin A × Fin B → ZMod p) × (Fin A × Fin B → ZMod p)
  let W := Fin M → Fin (A + 2 * M + B) → ZMod p
  let p0Lin (b : Fin B) : V →ₗ[ZMod p] (ZMod p)[X] :=
    ∑ a : Fin A, (LinearMap.mulRight (ZMod p) (X ^ a.1)).comp
      ((Algebra.linearMap (ZMod p) (ZMod p)[X]).comp
        ((LinearMap.proj (a, b)).comp (LinearMap.fst (ZMod p) _ _)))
  let r0Lin (b : Fin B) : V →ₗ[ZMod p] (ZMod p)[X] :=
    ∑ a : Fin A, (LinearMap.mulRight (ZMod p) (X ^ a.1)).comp
      ((Algebra.linearMap (ZMod p) (ZMod p)[X]).comp
        ((LinearMap.proj (a, b)).comp (LinearMap.snd (ZMod p) _ _)))
  let pLin (j : ℕ) (b : Fin B) : V →ₗ[ZMod p] (ZMod p)[X] :=
    (stepPoly f (fun k => -(k : ZMod p)) j).comp (p0Lin b)
  let rLin (j : ℕ) (b : Fin B) : V →ₗ[ZMod p] (ZMod p)[X] :=
    (stepPoly f (fun k => (q : ZMod p) - (k : ZMod p)) j).comp (r0Lin b)
  let HLin (j : ℕ) : V →ₗ[ZMod p] (ZMod p)[X] :=
    ∑ b : Fin B, (LinearMap.mulRight (ZMod p) (X ^ b.1)).comp (pLin j b + ε • rLin j b)
  let Φ : V →ₗ[ZMod p] W :=
    LinearMap.pi fun j => LinearMap.pi fun k => (Polynomial.lcoeff (ZMod p) k.1).comp (HLin j.1)
  have hfinW_lt : Module.finrank (ZMod p) W < Module.finrank (ZMod p) V := by
    have hV : Module.finrank (ZMod p) V = 2 * A * B := by
      simp only [V, Module.finrank_prod, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
      ring
    have hW : Module.finrank (ZMod p) W = M * (A + 2 * M + B) := by
      simp only [W, Module.finrank_pi_fintype, Module.finrank_self,
        Fintype.card_fin, Finset.sum_const, smul_eq_mul, Finset.card_univ, mul_one]
    rw [hV, hW]; exact hdim
  have hker_pos : 0 < Module.finrank (ZMod p) (LinearMap.ker Φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    have hle := Submodule.finrank_le (LinearMap.range Φ)
    omega
  obtain ⟨⟨uv, huv_ker⟩, huv_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have huv_ne0 : uv ≠ 0 := fun h => huv_ne (Subtype.ext h)
  have hp0_eq : ∀ b, p0Lin b uv = ∑ a : Fin A, C (uv.1 (a, b)) * X ^ a.1 := fun b => by
    simp [p0Lin, LinearMap.sum_apply, Polynomial.algebraMap_eq]; rfl
  have hr0_eq : ∀ b, r0Lin b uv = ∑ a : Fin A, C (uv.2 (a, b)) * X ^ a.1 := fun b => by
    simp [r0Lin, LinearMap.sum_apply, Polynomial.algebraMap_eq]; rfl
  have hdeg_pr : ∀ j b, (pLin j b uv).natDegree < A + 2 * j ∧ (rLin j b uv).natDegree < A + 2 * j := by
    have hsum : ∀ (w : Fin A × Fin B → ZMod p) (b : Fin B),
        (∑ a : Fin A, C (w (a, b)) * X ^ a.1).natDegree < A := fun w b => by
      refine (natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨hA_pos, fun a _ => ?_⟩
      exact ((natDegree_mul_le).trans (by rw [natDegree_C, zero_add, natDegree_X_pow])).trans_lt a.2
    intro j b
    exact ⟨natDegree_stepPoly_lt f hfd _ (by rw [hp0_eq]; exact hsum uv.1 b) j,
      natDegree_stepPoly_lt f hfd _ (by rw [hr0_eq]; exact hsum uv.2 b) j⟩
  have hH_zero : ∀ j < M, HLin j uv = 0 := by
    intro j hj
    ext k
    rw [coeff_zero]
    by_cases hk : k < A + 2 * M + B
    · have := congrFun (congrFun (LinearMap.mem_ker.mp huv_ker) ⟨j, hj⟩) ⟨k, hk⟩
      simpa [Φ] using this
    · apply coeff_eq_zero_of_natDegree_lt
      have hdegH : (HLin j uv).natDegree < A + 2 * M + B := by
        have hsum : (HLin j uv).natDegree < A + 2 * j + B := by
          simp only [HLin, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
            LinearMap.add_apply, LinearMap.smul_apply]
          refine (natDegree_sum_le _ _).trans_lt ?_
          rw [Finset.fold_max_lt]
          refine ⟨by omega, fun b _ => ?_⟩
          dsimp only [Function.comp_apply]
          have hadd : (pLin j b uv + ε • rLin j b uv).natDegree < A + 2 * j := by
            refine (natDegree_add_le _ _).trans_lt (max_lt (hdeg_pr j b).1 ?_)
            exact (natDegree_smul_le _ _).trans_lt (hdeg_pr j b).2
          have hm := natDegree_mul_le (p := pLin j b uv + ε • rLin j b uv) (q := X ^ b.1)
          rw [natDegree_X_pow] at hm
          omega
        omega
      omega
  let F (j : ℕ) : (ZMod p)[X] := ∑ b : Fin B, pLin j b uv * X ^ (b.1 * p)
  let G (j : ℕ) : (ZMod p)[X] := ∑ b : Fin B, rLin j b uv * X ^ (b.1 * p)
  let Q : (ZMod p)[X] := F 0 + G 0 * f ^ q
  have hderiv : ∀ j : ℕ, f ^ j * derivative^[j] Q = F j + G j * f ^ q := by
    intro j
    induction j with
    | zero => simp [Q]
    | succ j ih =>
      have hdF : derivative (F j) = ∑ b : Fin B, derivative (pLin j b uv) * X ^ (b.1 * p) := by
        simp [F, map_sum, derivative_mul, derivative_X_pow_mul_char]
      have hdG : derivative (G j) = ∑ b : Fin B, derivative (rLin j b uv) * X ^ (b.1 * p) := by
        simp [G, map_sum, derivative_mul, derivative_X_pow_mul_char]
      have hstep : f * derivative (f ^ j * derivative^[j] Q) =
          C (j : ZMod p) * derivative f * (f ^ j * derivative^[j] Q) + f ^ (j + 1) * derivative^[j + 1] Q := by
        rw [derivative_mul, Function.iterate_succ_apply', mul_add, ← mul_assoc, mul_derivative_pow]
        ring
      have hrhs : f * derivative (F j + G j * f ^ q) - C (j : ZMod p) * derivative f * (F j + G j * f ^ q) =
          F (j + 1) + G (j + 1) * f ^ q := by
        rw [derivative_add, derivative_mul, mul_add, mul_add, hdF, hdG]
        have hfq : f * (G j * derivative (f ^ q)) = C (q : ZMod p) * derivative f * G j * f ^ q := by
          have := mul_derivative_pow f q
          linear_combination G j * this
        have hF1 : F (j + 1) = f * (∑ b : Fin B, derivative (pLin j b uv) * X ^ (b.1 * p)) -
            C (j : ZMod p) * derivative f * F j := by
          simp only [F, pLin, stepPoly, LinearMap.comp_apply, LinearMap.add_apply,
            LinearMap.mulLeft_apply, map_neg, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_; ring
        have hG1 : G (j + 1) = f * (∑ b : Fin B, derivative (rLin j b uv) * X ^ (b.1 * p)) +
            C ((q : ZMod p) - (j : ZMod p)) * derivative f * G j := by
          simp only [G, rLin, stepPoly, LinearMap.comp_apply, LinearMap.add_apply,
            LinearMap.mulLeft_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_; ring
        rw [hfq, hF1, hG1, map_sub]
        ring
      rw [← ih] at hrhs
      linear_combination hrhs - hstep
  have hcoeff_FG : ∀ (w : Fin A × Fin B → ZMod p) (n : ℕ),
      (∑ b : Fin B, (∑ a : Fin A, C (w (a, b)) * X ^ a.1) * X ^ (b.1 * p)).coeff n =
        if h1 : n % p < A then if h2 : n / p < B then w (⟨n % p, h1⟩, ⟨n / p, h2⟩) else 0 else 0 := by
    intro w n
    simp only [Finset.sum_mul, mul_assoc, ← pow_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    have hunique : ∀ (b : Fin B) (a : Fin A), n = a.1 + b.1 * p ↔ a.1 = n % p ∧ b.1 = n / p := by
      intro b a
      constructor
      · intro heq
        have h1 : a.1 < p := by omega
        have hmod : n % p = a.1 := by rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
        have hdiv : n / p = b.1 := by
          rw [heq, Nat.add_mul_div_right _ _ hp_prime.pos, Nat.div_eq_of_lt h1, zero_add]
        exact ⟨hmod.symm, hdiv.symm⟩
      · rintro ⟨ha, hb⟩; rw [ha, hb, mul_comm, Nat.mod_add_div]
    split_ifs with h1 h2
    · rw [Finset.sum_eq_single ⟨n / p, h2⟩]
      · rw [Finset.sum_eq_single ⟨n % p, h1⟩]
        · have hok : n = n % p + n / p * p := (hunique ⟨n / p, h2⟩ ⟨n % p, h1⟩).mpr ⟨rfl, rfl⟩
          rw [if_pos hok, mul_one]
        · intro a _ hne
          have : ¬ (n = a.1 + (n / p) * p) := fun he => hne (Fin.ext ((hunique ⟨n / p, h2⟩ a).mp he).1)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hne
        refine Finset.sum_eq_zero fun a _ => ?_
        have : ¬ (n = a.1 + b.1 * p) := fun he => hne (Fin.ext ((hunique b a).mp he).2)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
      have : ¬ (n = a.1 + b.1 * p) := fun he => h2 (((hunique b a).mp he).2 ▸ b.2)
      simp [this]
    · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
      have : ¬ (n = a.1 + b.1 * p) := fun he => h1 (((hunique b a).mp he).1 ▸ a.2)
      simp [this]
  have hF0_eq : F 0 = ∑ b : Fin B, (∑ a : Fin A, C (uv.1 (a, b)) * X ^ a.1) * X ^ (b.1 * p) := by
    simp [F, pLin, stepPoly, hp0_eq]
  have hG0_eq : G 0 = ∑ b : Fin B, (∑ a : Fin A, C (uv.2 (a, b)) * X ^ a.1) * X ^ (b.1 * p) := by
    simp [G, rLin, stepPoly, hr0_eq]
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hF_mod : F 0 ≠ 0 → (F 0).natDegree % p < A := by
      intro hne
      by_contra hge
      have hlc : (F 0).coeff (F 0).natDegree = 0 := by
        rw [hF0_eq] at hge ⊢; rw [hcoeff_FG, dif_neg hge]
      exact leadingCoeff_ne_zero.mpr hne hlc
    have hG_mod : G 0 ≠ 0 → (G 0).natDegree % p < A := by
      intro hne
      by_contra hge
      have hlc : (G 0).coeff (G 0).natDegree = 0 := by
        rw [hG0_eq] at hge ⊢; rw [hcoeff_FG, dif_neg hge]
      exact leadingCoeff_ne_zero.mpr hne hlc
    by_cases hG0 : G 0 = 0
    · have hF0 : F 0 = 0 := by simpa [Q, hG0] using hQ0
      apply huv_ne0
      ext ⟨a, b⟩
      · have := congrArg (fun g : (ZMod p)[X] => g.coeff (a.1 + b.1 * p)) hF0
        rw [hF0_eq, hcoeff_FG, coeff_zero] at this
        have ha1 : a.1 < p := by omega
        have hmod : (a.1 + b.1 * p) % p = a.1 := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha1]
        have hdiv : (a.1 + b.1 * p) / p = b.1 := by
          rw [Nat.add_mul_div_right _ _ hp_prime.pos, Nat.div_eq_of_lt ha1, zero_add]
        simp only [hmod, a.2, ↓reduceDIte, hdiv, b.2] at this
        exact this
      · have := congrArg (fun g : (ZMod p)[X] => g.coeff (a.1 + b.1 * p)) hG0
        rw [hG0_eq, hcoeff_FG, coeff_zero] at this
        have ha1 : a.1 < p := by omega
        have hmod : (a.1 + b.1 * p) % p = a.1 := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha1]
        have hdiv : (a.1 + b.1 * p) / p = b.1 := by
          rw [Nat.add_mul_div_right _ _ hp_prime.pos, Nat.div_eq_of_lt ha1, zero_add]
        simp only [hmod, a.2, ↓reduceDIte, hdiv, b.2] at this
        exact this
    · have hfq_monic : (f ^ q).Monic := hfM.pow q
      have hfq_ne : f ^ q ≠ 0 := hfq_monic.ne_zero
      have hFeq : F 0 = -(G 0 * f ^ q) := eq_neg_of_add_eq_zero_left hQ0
      have hF0 : F 0 ≠ 0 := by rw [hFeq]; exact neg_ne_zero.mpr (mul_ne_zero hG0 hfq_ne)
      have hdeg_eq : (F 0).natDegree = (G 0).natDegree + 3 * q := by
        rw [hFeq, natDegree_neg, natDegree_mul hG0 hfq_ne, hfM.natDegree_pow, hfd]
        ring
      have h1 := hF_mod hF0
      have h2 := hG_mod hG0
      have h3q : 3 * q = p + (p - 3) / 2 := by omega
      have hmod := congrArg (· % p) hdeg_eq
      rw [h3q, ← add_assoc, Nat.add_mod, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show (p - 3) / 2 < p by omega),
        Nat.mod_eq_of_lt (show (G 0).natDegree % p + (p - 3) / 2 < p by omega)] at hmod
      omega
  let S := Finset.univ.filter (fun x : ZMod p => f.eval x ^ q = ε)
  have hmult : ∀ x ∈ S, M ≤ Q.rootMultiplicity x := by
    intro x hx
    have hfx : f.eval x ^ q = ε := (Finset.mem_filter.mp hx).2
    have hfx_ne : f.eval x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : q ≠ 0)] at hfx
      rw [← hfx, zero_pow (by decide : 2 ≠ 0)] at hε
      exact zero_ne_one hε
    rw [le_rootMultiplicity_iff hQ_ne]
    refine pow_X_sub_C_dvd_of_iterate_derivative_eval_zero hM_le_p fun j hj => ?_
    have hev := congrArg (eval x) (hderiv j)
    simp only [eval_mul, eval_pow, eval_add, hfx] at hev
    have hxp : ∀ b : Fin B, x ^ (b.1 * p) = x ^ b.1 := fun b => by
      rw [mul_comm, pow_mul, ZMod.pow_card]
    have hFG : (F j).eval x + (G j).eval x * ε = (HLin j uv).eval x := by
      simp only [F, G, HLin, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
        LinearMap.add_apply, LinearMap.smul_apply, eval_finsetSum, eval_mul, eval_pow, eval_X,
        eval_add, eval_smul, smul_eq_mul, Finset.sum_mul, hxp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_; ring
    rw [hFG, hH_zero j hj, eval_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero j hfx_ne)
  have hdegQ : Q.natDegree < (K + 2) * p := by
    have hAp : A ≤ p := Nat.div_le_self p 4
    have hdegFG : ∀ (g : Fin B → (ZMod p)[X]), (∀ b, (g b).natDegree < A) →
        (∑ b : Fin B, g b * X ^ (b.1 * p)).natDegree < B * p := by
      intro g hg
      refine (natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by nlinarith, fun b _ => ?_⟩
      dsimp only [Function.comp_apply]
      have hm := natDegree_mul_le (p := g b) (q := X ^ (b.1 * p))
      rw [natDegree_X_pow] at hm
      have hb : b.1 + 1 ≤ B := b.2
      have hgb := hg b
      have hmul : (b.1 + 1) * p ≤ B * p := Nat.mul_le_mul_right p hb
      linarith
    have hdegF0 : (F 0).natDegree < B * p := hdegFG _ fun b => (hdeg_pr 0 b).1
    have hdegG0 : (G 0).natDegree < B * p := hdegFG _ fun b => (hdeg_pr 0 b).2
    have hdegG0f : (G 0 * f ^ q).natDegree < (K + 2) * p := by
      have hm := natDegree_mul_le (p := G 0) (q := f ^ q)
      have hfq : (f ^ q).natDegree = 3 * q := by rw [hfM.natDegree_pow, hfd]; ring
      have hq3 : 3 * q < 2 * p := by omega
      have hBK : B * p + 2 * p = (K + 2) * p := by change K * p + 2 * p = (K + 2) * p; ring
      linarith
    have hBK2 : B * p ≤ (K + 2) * p := by change K * p ≤ (K + 2) * p; nlinarith
    exact (natDegree_add_le _ _).trans_lt (max_lt (lt_of_lt_of_le hdegF0 hBK2) hdegG0f)
  have hS_le : S.card * M ≤ Q.natDegree := by
    calc S.card * M = ∑ _ ∈ S, M := by simp
      _ ≤ ∑ x ∈ S, Q.roots.count x := Finset.sum_le_sum fun x hx => by
            rw [count_roots]; exact hmult x hx
      _ ≤ Q.roots.card := by
            calc ∑ x ∈ S, Q.roots.count x ≤ ∑ x ∈ Q.roots.toFinset, Q.roots.count x := by
                  rw [← Finset.sum_filter_ne_zero]
                  refine Finset.sum_le_sum_of_subset fun x hx => ?_
                  exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero (Finset.mem_filter.mp hx).2))
              _ = Q.roots.card := Multiset.toFinset_sum_count_eq _
      _ ≤ Q.natDegree := card_roots' Q
  have hM2 : M + 44 = 2 * K := by omega
  have hSM : 2 * S.card * M ≤ 2 * (K + 2) * p := by
    have : S.card * M ≤ (K + 2) * p := hS_le.trans hdegQ.le
    linarith
  have hbound : 2 * (K + 2) * p ≤ (p + 50 * K) * M := by
    have h48 : 48 * p ≤ 50 * K * M := by
      clear * - hK_ge hK_lt hM2
      nlinarith
    have h1 : 2 * (K + 2) = M + 48 := by omega
    rw [h1, add_mul, mul_comm M p, add_mul]
    linarith
  exact Nat.le_of_mul_le_mul_right (hSM.trans hbound) hM_pos

/- Part 2: Point count bounds for elliptic curves over `ZMod p` -/

lemma card_quad_roots_le {p : ℕ} [Fact p.Prime] (b c : ZMod p) :
    (Finset.univ.filter (fun y : ZMod p => y ^ 2 + b * y + c = 0)).card ≤ 2 := by
  let g : (ZMod p)[X] := X ^ 2 + C b * X + C c
  have hgn : g.natDegree = 2 := by
    have h1 : (C b * X + C c).natDegree < (X ^ 2 : (ZMod p)[X]).natDegree := by
      rw [natDegree_X_pow]
      refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by rw [natDegree_C]; decide))
      exact (natDegree_mul_le).trans_lt (by rw [natDegree_C, natDegree_X]; decide)
    rw [show g = X ^ 2 + (C b * X + C c) by ring, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hg0 : g ≠ 0 := by intro h; rw [h, natDegree_zero] at hgn; exact absurd hgn (by decide)
  calc (Finset.univ.filter (fun y : ZMod p => y ^ 2 + b * y + c = 0)).card
      ≤ g.roots.toFinset.card := Finset.card_le_card fun y hy => by
        rw [Multiset.mem_toFinset, mem_roots hg0, IsRoot, eval_add, eval_add, eval_pow, eval_mul,
          eval_C, eval_C, eval_X]
        exact (Finset.mem_filter.mp hy).2
    _ ≤ g.roots.card := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := card_roots' g
    _ = 2 := hgn

lemma card_point_bound_all {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    |(p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)| ≤ (p : ℤ) := by
  classical
  have : W.toAffine.IsElliptic := inferInstanceAs W.IsElliptic
  have hcard : Nat.card W.toAffine.Point =
      1 + (Finset.univ.filter (fun xy : ZMod p × ZMod p => W.toAffine.Equation xy.1 xy.2)).card := by
    rw [Nat.card_congr W.toAffine.pointEquiv]
    change Nat.card (Option {xy : ZMod p × ZMod p // W.toAffine.Equation xy.1 xy.2}) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype, add_comm]
  have hle : (Finset.univ.filter (fun xy : ZMod p × ZMod p => W.toAffine.Equation xy.1 xy.2)).card ≤ 2 * p := by
    have hsplit : (Finset.univ.filter (fun xy : ZMod p × ZMod p => W.toAffine.Equation xy.1 xy.2)).card =
        ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => W.toAffine.Equation x y)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun xy _ => ⟨xy.1, xy.2⟩) (fun xy hxy => ?_)
        (by rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h; cases h; rfl) (fun ⟨x, y⟩ h => ?_)
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hxy ⊢; exact hxy
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
        exact ⟨(x, y), by simp [h], rfl⟩
    rw [hsplit]
    calc ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => W.toAffine.Equation x y)).card
        ≤ ∑ _x : ZMod p, 2 := Finset.sum_le_sum fun x _ => by
            have heq : Finset.univ.filter (fun y : ZMod p => W.toAffine.Equation x y) =
                Finset.univ.filter (fun y : ZMod p =>
                  y ^ 2 + (W.a₁ * x + W.a₃) * y + -(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0) := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [WeierstrassCurve.Affine.equation_iff]
              change y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ ↔ _
              constructor <;> intro h <;> linear_combination h
            rw [heq]
            exact card_quad_roots_le _ _
      _ = 2 * p := by simp [ZMod.card, mul_comm]
  rw [hcard, abs_le]
  omega

lemma card_point_bound_large {p : ℕ} [Fact p.Prime] (hp : 2500 ≤ p)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    |(p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)| ≤ 51 * (Nat.sqrt p : ℤ) := by
  classical
  have : W.toAffine.IsElliptic := inferInstanceAs W.IsElliptic
  have hp_prime : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [Ne, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (by decide) h; omega
  let f : (ZMod p)[X] := X ^ 3 + C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 +
    C (W.a₄ + W.a₁ * W.a₃ / 2) * X + C (W.a₆ + W.a₃ ^ 2 / 4)
  have hf_tail : (C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 +
      C (W.a₄ + W.a₁ * W.a₃ / 2) * X + C (W.a₆ + W.a₃ ^ 2 / 4)).natDegree < 3 := by
    refine (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · exact (natDegree_mul_le).trans_lt (by rw [natDegree_C, natDegree_X_pow]; decide)
    · exact (natDegree_mul_le).trans_lt (by rw [natDegree_C, natDegree_X]; decide)
    · rw [natDegree_C]; decide
  have hf_eq : f = X ^ 3 + (C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 +
      C (W.a₄ + W.a₁ * W.a₃ / 2) * X + C (W.a₆ + W.a₃ ^ 2 / 4)) := by ring
  have hfd : f.natDegree = 3 := by
    rw [hf_eq, natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
  have hfM : f.Monic := by
    rw [hf_eq]
    exact (monic_X_pow 3).add_of_left
      ((degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hf_tail)).trans_eq (degree_X_pow 3).symm)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2ne h2ne
  let q : ℕ := (p - 1) / 2
  have h2q : 2 * q = p - 1 := by
    have := hp_prime.eq_two_or_odd.resolve_left (by omega); omega
  let S₀ := Finset.univ.filter (fun x : ZMod p => f.eval x = 0)
  let S₁ := Finset.univ.filter (fun x : ZMod p => f.eval x ^ q = 1)
  let S₂ := Finset.univ.filter (fun x : ZMod p => f.eval x ^ q = -1)
  have h1ne : (1 : ZMod p) ≠ -1 := fun h => h2ne (by linear_combination h)
  have hpart : S₀.card + S₁.card + S₂.card = p := by
    have hd01 : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun x _ h0 h1 => by
      rw [h0, zero_pow (by omega : q ≠ 0)] at h1; exact zero_ne_one h1
    have hd02 : Disjoint S₀ S₂ := Finset.disjoint_filter.mpr fun x _ h0 h2 => by
      rw [h0, zero_pow (by omega : q ≠ 0)] at h2; exact zero_ne_one (by linear_combination -h2)
    have hd12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun x _ h1 h2 => h1ne (h1.symm.trans h2)
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩)]
    have huniv : S₀ ∪ S₁ ∪ S₂ = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S₀, S₁, S₂]
      by_cases h0 : f.eval x = 0
      · exact Or.inl (Or.inl h0)
      · have hsq : (f.eval x ^ q) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, h2q]; exact ZMod.pow_card_sub_one_eq_one h0
        rcases sq_eq_one_iff.mp hsq with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
    rw [huniv, Finset.card_univ, ZMod.card]
  have hsq_iff : ∀ a : ZMod p, a ≠ 0 → (a ^ q = 1 ↔ ∃ u : ZMod p, u ^ 2 = a) := by
    let sqHom : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom 2
    let R := Finset.univ.filter (fun u : (ZMod p)ˣ => u ^ q = 1)
    have hR_le : R.card ≤ q := by
      let g : (ZMod p)[X] := X ^ q - 1
      have hg0 : g ≠ 0 := by
        intro h; have := congrArg (fun r : (ZMod p)[X] => r.coeff q) h
        rw [coeff_zero, coeff_sub, coeff_X_pow, coeff_one, if_pos rfl, if_neg (by omega : q ≠ 0),
          sub_zero] at this
        exact one_ne_zero this
      have hgd : g.natDegree ≤ q := (natDegree_sub_le _ _).trans (by simp)
      calc R.card ≤ g.roots.toFinset.card :=
            Finset.card_le_card_of_injOn (fun u => (u : ZMod p))
              (fun u hu => by
                rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hg0, IsRoot, eval_sub, eval_pow, eval_X, eval_one]
                have := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
                have := congrArg (Units.val : (ZMod p)ˣ → ZMod p) this
                simpa [sub_eq_zero] using this)
              (fun _ _ _ _ h => Units.ext h)
        _ ≤ g.roots.card := Multiset.toFinset_card_le _
        _ ≤ g.natDegree := card_roots' g
        _ ≤ q := hgd
    have himg_sub : Finset.univ.image sqHom ⊆ R := by
      intro u hu
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, sqHom, powMonoidHom_apply, ← pow_mul, h2q]
      ext; push_cast; exact ZMod.pow_card_sub_one_eq_one v.ne_zero
    have himg_card : (Finset.univ.image sqHom).card = q := by
      have hfib : ∀ u ∈ Finset.univ.image sqHom, (Finset.univ.filter (fun v => sqHom v = u)).card = 2 := by
        intro u hu
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
        have hset : Finset.univ.filter (fun w => sqHom w = sqHom v) = {v, -v} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, sqHom, powMonoidHom_apply, Units.ext_iff, Units.val_pow_eq_pow_val,
            Units.val_neg, sq_eq_sq_iff_eq_or_eq_neg]
        rw [hset, Finset.card_pair]
        intro heq
        have hval := congrArg Units.val heq
        rw [Units.val_neg] at hval
        exact v.ne_zero (mul_left_cancel₀ h2ne (by linear_combination hval))
      have htot := Finset.card_eq_sum_card_image sqHom Finset.univ
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
        ZMod.card_units] at htot
      omega
    have heq_set : Finset.univ.image sqHom = R := Finset.eq_of_subset_of_card_le himg_sub (by omega)
    intro a ha
    let au : (ZMod p)ˣ := Units.mk0 a ha
    constructor
    · intro hq
      have hmem : au ∈ R := by
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Units.ext_iff,
          Units.val_pow_eq_pow_val, Units.val_one]
        exact hq
      rw [← heq_set, Finset.mem_image] at hmem
      obtain ⟨v, _, hv⟩ := hmem
      exact ⟨v, congrArg Units.val hv⟩
    · rintro ⟨u, rfl⟩
      rw [← pow_mul, h2q]
      exact ZMod.pow_card_sub_one_eq_one (fun h0 => ha (by rw [h0, zero_pow (by decide)]))
  have hcard_pt : Nat.card W.toAffine.Point = 1 + S₀.card + 2 * S₁.card := by
    have h1 : Nat.card W.toAffine.Point =
        1 + (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = f.eval xy.1)).card := by
      rw [Nat.card_congr W.toAffine.pointEquiv]
      change Nat.card (Option {xy : ZMod p × ZMod p // W.toAffine.Equation xy.1 xy.2}) = _
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype, add_comm]
      congr 1
      refine Finset.card_bij (fun xy _ => (xy.1, xy.2 + (W.a₁ * xy.1 + W.a₃) / 2))
        (fun xy hxy => ?_) (fun xy₁ _ xy₂ _ h => ?_) (fun xy hxy => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
        rw [WeierstrassCurve.Affine.equation_iff] at hxy
        change xy.2 ^ 2 + W.a₁ * xy.1 * xy.2 + W.a₃ * xy.2 =
          xy.1 ^ 3 + W.a₂ * xy.1 ^ 2 + W.a₄ * xy.1 + W.a₆ at hxy
        simp only [f, eval_add, eval_mul, eval_pow, eval_C, eval_X]
        field_simp [h2ne, h4ne]; linear_combination 16 * hxy
      · simp only [Prod.mk.injEq] at h
        obtain ⟨hx, hy⟩ := h
        exact Prod.ext hx (by rw [hx] at hy; exact add_right_cancel hy)
      · refine ⟨(xy.1, xy.2 - (W.a₁ * xy.1 + W.a₃) / 2), ?_, by ext <;> simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
        rw [WeierstrassCurve.Affine.equation_iff]
        change (xy.2 - (W.a₁ * xy.1 + W.a₃) / 2) ^ 2 + W.a₁ * xy.1 * (xy.2 - (W.a₁ * xy.1 + W.a₃) / 2) +
            W.a₃ * (xy.2 - (W.a₁ * xy.1 + W.a₃) / 2) =
          xy.1 ^ 3 + W.a₂ * xy.1 ^ 2 + W.a₄ * xy.1 + W.a₆
        simp only [f, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hxy
        field_simp [h2ne, h4ne] at hxy ⊢
        apply mul_left_cancel₀ h2ne
        linear_combination hxy
    rw [h1, add_assoc]
    congr 1
    have hsplit : (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = f.eval xy.1)).card =
        ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = f.eval x)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun xy _ => ⟨xy.1, xy.2⟩) (fun xy hxy => ?_)
        (by rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h; cases h; rfl) (fun ⟨x, y⟩ h => ?_)
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hxy ⊢; exact hxy
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
        exact ⟨(x, y), by simp [h], rfl⟩
    rw [hsplit]
    have hfib_card : ∀ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = f.eval x)).card =
        (if x ∈ S₀ then 1 else 0) + (if x ∈ S₁ then 2 else 0) := by
      intro x
      by_cases h0 : f.eval x = 0
      · have hx0 : x ∈ S₀ := by simp [S₀, h0]
        have hx1 : x ∉ S₁ := by simp [S₁, h0, zero_pow (by omega : q ≠ 0)]
        rw [if_pos hx0, if_neg hx1, add_zero, h0]
        have : Finset.univ.filter (fun y : ZMod p => y ^ 2 = 0) = {0} := by ext y; simp
        rw [this, Finset.card_singleton]
      · have hx0 : x ∉ S₀ := by simp [S₀, h0]
        rw [if_neg hx0, zero_add]
        by_cases h1 : f.eval x ^ q = 1
        · have hx1 : x ∈ S₁ := by simp [S₁, h1]
          rw [if_pos hx1]
          obtain ⟨u, hu⟩ := (hsq_iff (f.eval x) h0).mp h1
          have hset : Finset.univ.filter (fun y : ZMod p => y ^ 2 = f.eval x) = {u, -u} := by
            ext y; simp [← hu, sq_eq_sq_iff_eq_or_eq_neg]
          rw [hset, Finset.card_pair]
          intro heq
          have hu0 : u = 0 := mul_left_cancel₀ h2ne (by linear_combination heq)
          exact h0 (by rw [← hu, hu0, zero_pow (by decide)])
        · have hx1 : x ∉ S₁ := by simp [S₁, h1]
          rw [if_neg hx1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y _ hy
          exact h1 ((hsq_iff (f.eval x) h0).mpr ⟨y, hy⟩)
    simp_rw [hfib_card, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul, mul_one, mul_comm _ 2]
  have hS0 : S₀.card ≤ 3 := by
    calc S₀.card ≤ f.roots.toFinset.card := Finset.card_le_card fun x hx => by
          rw [Multiset.mem_toFinset, mem_roots hfM.ne_zero, IsRoot]; exact (Finset.mem_filter.mp hx).2
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := card_roots' f
      _ = 3 := hfd
  have hS1 : 2 * S₁.card ≤ p + 50 * Nat.sqrt p := stepanov_bound hp f hfM hfd 1 (by simp)
  have hS2 : 2 * S₂.card ≤ p + 50 * Nat.sqrt p := stepanov_bound hp f hfM hfd (-1) (by simp)
  have hK : 50 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by omega)
  rw [hcard_pt, abs_le]
  omega

/- Part 3: Local power series bounds -/

lemma local_recurrence_of_mul_eq_one (a c : ℤ) (S : PowerSeries ℤ)
    (h : ((1 - C a * X + C c * X ^ 2 : ℤ[X]) : PowerSeries ℤ) * S = 1) :
    PowerSeries.coeff 0 S = 1 ∧ PowerSeries.coeff 1 S = a ∧
      ∀ k, PowerSeries.coeff (k + 2) S = a * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S := by
  have hS : S = 1 + PowerSeries.X * (PowerSeries.C a * S - PowerSeries.C c * (PowerSeries.X * S)) := by
    have h' : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2) * S = 1 := by
      simpa only [coe_add, coe_sub, coe_mul, coe_C, coe_X, coe_pow, coe_one] using h
    linear_combination h'
  have hsucc : ∀ n, PowerSeries.coeff (n + 1) S =
      a * PowerSeries.coeff n S - c * PowerSeries.coeff n (PowerSeries.X * S) := fun n => by
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
  have h0 : PowerSeries.coeff 0 S = 1 := by
    conv_lhs => rw [hS]
    simp
  exact ⟨h0, by rw [hsucc 0, h0, PowerSeries.coeff_zero_X_mul]; ring,
    fun k => by rw [show k + 2 = (k + 1) + 1 from rfl, hsucc (k + 1), PowerSeries.coeff_succ_X_mul]⟩

lemma recurrence_bound_all {p : ℕ} (hp : 2 ≤ p) {a c : ℤ} (ha : |a| ≤ p) (hc : c = 0 ∨ c = p)
    {u : ℕ → ℤ} (h0 : u 0 = 1) (h1 : u 1 = a) (hrec : ∀ k, u (k + 2) = a * u (k + 1) - c * u k) :
    ∀ k, |(u k : ℝ)| ≤ (k + 1 : ℝ) * (p : ℝ) ^ k := by
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have haR : |(a : ℝ)| ≤ p := by exact_mod_cast ha
  rcases hc with rfl | rfl
  · have hu : ∀ k, u k = a ^ k := fun k => by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        rcases k with _ | _ | k
        · simp [h0]
        · simp [h1]
        · rw [hrec k, zero_mul, sub_zero, ih (k + 1) (by omega), ← pow_succ']
    intro k
    rw [hu k, Int.cast_pow, abs_pow]
    calc |(a : ℝ)| ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg _) haR k
      _ ≤ (k + 1 : ℝ) * (p : ℝ) ^ k := le_mul_of_one_le_left (by positivity) (by linarith)
  · have hex : ∃ α β : ℂ, α + β = a ∧ α * β = p ∧ ‖α‖ ≤ p ∧ ‖β‖ ≤ p := by
      let D : ℝ := (a : ℝ) ^ 2 - 4 * (p : ℝ)
      by_cases hD : 0 ≤ D
      · have hs : Real.sqrt D ≤ p := (Real.sqrt_le_left hp0).mpr <| by
          dsimp [D]; nlinarith [sq_abs (a : ℝ), abs_nonneg (a : ℝ)]
        refine ⟨(((a : ℝ) + Real.sqrt D) / 2 : ℝ), (((a : ℝ) - Real.sqrt D) / 2 : ℝ), ?_, ?_, ?_, ?_⟩
        · norm_cast; ring
        · norm_cast; dsimp [D] at *; nlinarith [Real.mul_self_sqrt hD]
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [(abs_le.mp haR).1, (abs_le.mp haR).2, Real.sqrt_nonneg D]
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [(abs_le.mp haR).1, (abs_le.mp haR).2, Real.sqrt_nonneg D]
      · push Not at hD
        have hsqD : Real.sqrt (-D) * Real.sqrt (-D) = -D := Real.mul_self_sqrt (by linarith)
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
        refine ⟨⟨(a : ℝ) / 2, Real.sqrt (-D) / 2⟩, ⟨(a : ℝ) / 2, -(Real.sqrt (-D) / 2)⟩, ?_, ?_, ?_, ?_⟩
        · apply Complex.ext <;> simp
        · apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im]
          · dsimp only [D] at hsqD; nlinarith
          · ring
        · rw [← sq_le_sq₀ (norm_nonneg _) hp0, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          dsimp only [D] at hsqD ⊢; nlinarith
        · rw [← sq_le_sq₀ (norm_nonneg _) hp0, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          dsimp only [D] at hsqD ⊢; nlinarith
    obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := hex
    have hform : ∀ k, (u k : ℂ) = ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        rcases k with _ | _ | k
        · simp [h0]
        · simp [h1, Finset.sum_range_succ, add_comm, hsum]
        · rw [hrec k, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
            ih (k + 1) (by omega), ih k (by omega), ← hsum, ← hprod]
          rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          have hA : ∑ j ∈ Finset.range (k + 2), α * (α ^ j * β ^ (k + 1 - j)) =
              α ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), α * β * (α ^ j * β ^ (k - j)) := by
            rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, ← pow_succ', add_comm]
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
            ring
          have hB : ∑ j ∈ Finset.range (k + 2), β * (α ^ j * β ^ (k + 1 - j)) =
              ∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 2 - j) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [show k + 2 - j = (k + 1 - j) + 1 by omega, pow_succ]
            ring
          rw [hA, hB, add_sub_right_comm, add_sub_cancel_right]
          conv_rhs => rw [show k + 1 + 1 + 1 = (k + 2) + 1 from rfl, Finset.sum_range_succ]
          simp only [show k + 1 + 1 = k + 2 from rfl, Nat.sub_self, pow_zero, mul_one, add_comm]
    intro k
    calc |(u k : ℝ)| = ‖(u k : ℂ)‖ := by rw [← Complex.norm_intCast]
      _ = ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖ := by rw [hform k]
      _ ≤ ∑ j ∈ Finset.range (k + 1), ‖α ^ j * β ^ (k - j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (k + 1), (p : ℝ) ^ k := Finset.sum_le_sum fun j hj => by
            have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [norm_mul, norm_pow, norm_pow]
            calc ‖α‖ ^ j * ‖β‖ ^ (k - j) ≤ (p : ℝ) ^ j * (p : ℝ) ^ (k - j) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα _)
                    (pow_le_pow_left₀ (norm_nonneg _) hβ _) (by positivity) (by positivity)
              _ = (p : ℝ) ^ k := by rw [← pow_add, Nat.add_sub_of_le hj']
      _ = (k + 1 : ℝ) * (p : ℝ) ^ k := by simp [Finset.sum_const]

lemma recurrence_bound_large {p : ℕ} {a c : ℤ} (ha : |(a : ℝ)| ≤ 51 * Real.sqrt p)
    (hc : c = 0 ∨ c = p) {u : ℕ → ℤ} (h0 : u 0 = 1) (h1 : u 1 = a)
    (hrec : ∀ k, u (k + 2) = a * u (k + 1) - c * u k) :
    ∀ k, |(u k : ℝ)| ≤ (52 * Real.sqrt p) ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · simp [h0]
    · simpa [h1] using ha.trans (by nlinarith [Real.sqrt_nonneg p])
    · have hcR : |(c : ℝ)| ≤ p := by rcases hc with rfl | rfl <;> simp
      have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (Nat.cast_nonneg p)
      have hsub := abs_sub ((a : ℝ) * (u (k + 1) : ℝ)) ((c : ℝ) * (u k : ℝ))
      have hstep : |(u (k + 2) : ℝ)| ≤ |(a : ℝ)| * |(u (k + 1) : ℝ)| + |(c : ℝ)| * |(u k : ℝ)| := by
        rw [hrec k]; push_cast; simpa only [abs_mul] using hsub
      have h1' := ih (k + 1) (by omega)
      have h2' := ih k (by omega)
      have hpos : 0 ≤ (52 * Real.sqrt p) ^ k := by positivity
      have hA : |(a : ℝ)| * |(u (k + 1) : ℝ)| ≤ 51 * Real.sqrt p * (52 * Real.sqrt p) ^ (k + 1) :=
        mul_le_mul ha h1' (abs_nonneg _) (by positivity)
      have hB : |(c : ℝ)| * |(u k : ℝ)| ≤ (p : ℝ) * (52 * Real.sqrt p) ^ k :=
        mul_le_mul hcR h2' (abs_nonneg _) (Nat.cast_nonneg p)
      rw [pow_succ] at hA
      rw [pow_succ, pow_succ]
      nlinarith

/- Part 4: L-function coefficients and absolute convergence on `Re s > 3/2` -/

lemma card_residueField_eq (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

lemma LFunction_isMultiplicative (E : WeierstrassCurve ℚ) : E.LFunction.IsMultiplicative := by
  refine ArithmeticFunction.isMultiplicative_eulerProduct _ fun v => ?_
  refine ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ ?_ _ (by simp [WeierstrassCurve.localPowerSeries])
  rw [card_residueField_eq]
  exact (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow

lemma LFunction_prime_pow_eq (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm p :
        IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm p :
            IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)).adicCompletionIntegers ℚ)) := by
  classical
  let v₀ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm p
  let q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) → ℕ :=
    fun v => Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let F : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) → PowerSeries ℤ :=
    fun v => (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have : Northcott q := ⟨fun n => by
    simp only [q, card_residueField_eq]
    exact (Set.finite_Iic n).preimage fun v _ w _ h =>
      Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)⟩
  have hF : ∀ v, (F v).constantCoeff = 1 := fun v => by simp [F, WeierstrassCurve.localPowerSeries]
  obtain ⟨s, hs, hv₀s⟩ := ((ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q F hF ((p : ℕ) ^ k)).and
    (Filter.eventually_ge_atTop {v₀})).exists
  have hmem : v₀ ∈ s := Finset.singleton_subset_iff.mp hv₀s
  have htriv : ∀ (f g : ArithmeticFunction ℤ), (∀ j, g ((p : ℕ) ^ j) = if j = 0 then 1 else 0) →
      ∀ m, (f * g) ((p : ℕ) ^ m) = f ((p : ℕ) ^ m) := by
    intro f g hg m
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b),
      Nat.sum_divisors_prime_pow p.2, Finset.sum_eq_single m]
    · rw [Nat.pow_div le_rfl p.2.pos, Nat.sub_self, hg 0, if_pos rfl, mul_one]
    · intro b hb hbm
      have hle : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      rw [Nat.pow_div hle p.2.pos, hg, if_neg (by omega), mul_zero]
    · intro h; simp at h
  have hrest : ∀ j, (∏ i ∈ s.erase v₀, ArithmeticFunction.ofPowerSeries (q i) (F i)) ((p : ℕ) ^ j) =
      if j = 0 then 1 else 0 := by
    have hind : ∀ t : Finset _, (∀ i ∈ t, i ≠ v₀) →
        ∀ j, (∏ i ∈ t, ArithmeticFunction.ofPowerSeries (q i) (F i)) ((p : ℕ) ^ j) =
          if j = 0 then 1 else 0 := by
      intro t ht
      induction t using Finset.induction_on with
      | empty =>
        intro j
        rcases j with _ | j
        · simp
        · simp [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow (Nat.succ_ne_zero j) p.2.one_lt).ne']
      | insert i t hit ih =>
        intro j
        rw [Finset.prod_insert hit, htriv _ _ (ih fun x hx => ht x (Finset.mem_insert_of_mem hx))]
        rcases j with _ | j
        · simp [hF i]
        · have hqi : q i = ((Rat.HeightOneSpectrum.primesEquiv i : Nat.Primes) : ℕ) := card_residueField_eq i
          have hne : q i ≠ (p : ℕ) := fun heq => ht i (Finset.mem_insert_self i t) <| by
            rw [show v₀ = Rat.HeightOneSpectrum.primesEquiv.symm p from rfl, Equiv.eq_symm_apply]
            exact Subtype.ext (hqi.symm.trans heq)
          have hqp : (q i).Prime := hqi ▸ (Rat.HeightOneSpectrum.primesEquiv i).2
          rw [if_neg (Nat.succ_ne_zero j), ArithmeticFunction.ofPowerSeries_apply hqp.one_lt,
            Function.extend_apply']
          · rfl
          · rintro ⟨r, hr⟩
            have hr0 : r ≠ 0 := by
              rintro rfl; rw [pow_zero] at hr
              exact (Nat.one_lt_pow (Nat.succ_ne_zero j) p.2.one_lt).ne hr
            exact hne ((Nat.prime_dvd_prime_iff_eq hqp p.2).mp
              (hqp.dvd_of_dvd_pow (hr ▸ dvd_pow_self (q i) hr0)))
    exact hind (s.erase v₀) fun i hi => (Finset.mem_erase.mp hi).1
  have hL : E.LFunction ((p : ℕ) ^ k) = (∏ i ∈ s, ArithmeticFunction.ofPowerSeries (q i) (F i)) ((p : ℕ) ^ k) :=
    hs.symm
  rw [hL, ← Finset.mul_prod_erase s _ hmem, htriv _ _ hrest]
  have hq0 : q v₀ = (p : ℕ) := by simp [q, card_residueField_eq, v₀]
  rw [hq0, ArithmeticFunction.ofPowerSeries_apply_pow p.2.one_lt]

lemma LFunction_prime_pow_bounds (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) :
    (∀ k : ℕ, |(E.LFunction (p ^ k) : ℝ)| ≤ (k + 1 : ℝ) * (p : ℝ) ^ k) ∧
    (2500 ≤ p → ∀ k : ℕ, |(E.LFunction (p ^ k) : ℝ)| ≤ (52 * Real.sqrt p) ^ k) := by
  let P : Nat.Primes := ⟨p, hp⟩
  let v₀ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm P
  let R := v₀.adicCompletionIntegers ℚ
  let K := v₀.adicCompletion ℚ
  let EK := E.baseChange K
  let W' := EK.minimal R
  have hpeq : ((Rat.HeightOneSpectrum.primesEquiv v₀ : Nat.Primes) : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ P)
  have hcard : Nat.card (IsLocalRing.ResidueField R) = p := by rw [card_residueField_eq, hpeq]
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v₀ : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v₀).2⟩
  let e : IsLocalRing.ResidueField R ≃+* ZMod p :=
    ((IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v₀).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).trans (ZMod.ringEquivCongr hpeq)
  have hex : ∃ a c : ℤ, (c = 0 ∨ c = p) ∧ |a| ≤ p ∧ (2500 ≤ p → |(a : ℝ)| ≤ 51 * Real.sqrt p) ∧
      EK.localPolynomial R = 1 - C a * X + C c * X ^ 2 := by
    unfold WeierstrassCurve.localPolynomial
    split_ifs with hgood hsplit hmult
    · have : (W'.reduction R).IsElliptic := (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hgood
      have : ((W'.reduction R).map e.toRingHom).IsElliptic := by
        rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
        exact ((W'.reduction R).isElliptic_iff.mp inferInstance).map e.toRingHom
      have hpt : Nat.card (W'.reduction R).toAffine.Point =
          Nat.card ((W'.reduction R).map e.toRingHom).toAffine.Point :=
        Nat.card_congr
          { toFun := fun | .zero => .zero | .some x y h => .some (e x) (e y) (((W'.reduction R).toAffine.map_nonsingular e.injective x y).mpr h)
            invFun := fun
              | .zero => .zero
              | .some x y h => .some (e.symm x) (e.symm y) <| by
                  simpa using ((W'.reduction R).toAffine.map_nonsingular (f := e.toRingHom) e.injective (e.symm x) (e.symm y)).mp (by simpa using h)
            left_inv := by rintro (_ | _) <;> simp
            right_inv := by rintro (_ | _) <;> simp }
      refine ⟨(p : ℤ) + 1 - Nat.card (W'.reduction R).toAffine.Point, p, Or.inr rfl, ?_, ?_, by rw [hcard]⟩
      · rw [hpt]; exact card_point_bound_all _
      · intro h25
        rw [hpt]
        have hb : |((p : ℤ) + 1 - Nat.card ((W'.reduction R).map e.toRingHom).toAffine.Point : ℝ)| ≤
            51 * (Nat.sqrt p : ℝ) := by exact_mod_cast card_point_bound_large h25 _
        have hsq : (Nat.sqrt p : ℝ) ≤ Real.sqrt p := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          exact_mod_cast (by simpa [sq] using Nat.sqrt_le p : (Nat.sqrt p) ^ 2 ≤ p)
        simpa using hb.trans (by linarith)
    · refine ⟨1, 0, Or.inl rfl, by have := hp.two_le; norm_num; omega, fun h25 => ?_, by simp⟩
      have : (1 : ℝ) ≤ Real.sqrt p := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ p))
      norm_num; linarith
    · refine ⟨-1, 0, Or.inl rfl, by have := hp.two_le; norm_num; omega, fun h25 => ?_, by simp⟩
      have : (1 : ℝ) ≤ Real.sqrt p := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ p))
      norm_num; linarith
    · exact ⟨0, 0, Or.inl rfl, by positivity, fun _ => by simp, by simp⟩
  obtain ⟨a, c, hc, ha1, ha2, hpoly⟩ := hex
  have hmul : ((1 - C a * X + C c * X ^ 2 : ℤ[X]) : PowerSeries ℤ) * EK.localPowerSeries R = 1 := by
    rw [← hpoly]; exact PowerSeries.mul_invOfUnit _ 1 (by rw [hpoly]; simp)
  obtain ⟨h0, h1, hrec⟩ := local_recurrence_of_mul_eq_one a c _ hmul
  have hpow : ∀ k, E.LFunction (p ^ k) = PowerSeries.coeff k (EK.localPowerSeries R) :=
    LFunction_prime_pow_eq E P
  simp_rw [hpow]
  exact ⟨recurrence_bound_all hp.two_le ha1 hc h0 h1 hrec,
    fun h25 => recurrence_bound_large (ha2 h25) hc h0 h1 hrec⟩

lemma summable_finset_pi_prod {ι : Type} [DecidableEq ι] (S : Finset ι) (g : ι → ℕ → ℝ)
    (hnn : ∀ i ∈ S, ∀ k, 0 ≤ g i k) (hsum : ∀ i ∈ S, Summable (g i)) :
    Summable (fun e : S → ℕ => ∏ i : S, g i.1 (e i)) := by
  induction S using Finset.induction_on with
  | empty => exact Summable.of_finite
  | insert a s ha ih =>
    have ih' := ih (fun i hi => hnn i (Finset.mem_insert_of_mem hi))
      (fun i hi => hsum i (Finset.mem_insert_of_mem hi))
    let eqv : (↥(insert a s) → ℕ) ≃ ℕ × (↥s → ℕ) :=
      { toFun := fun e => (e ⟨a, Finset.mem_insert_self a s⟩, fun i => e ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i => if h : i.1 = a then p.1 else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun e => by
          ext ⟨i, hi⟩; dsimp; split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨k, e⟩ => by
          ext
          · simp
          · simp [ne_of_mem_of_not_mem _ ha] }
    rw [← eqv.symm.summable_iff]
    have hprod := Summable.mul_of_nonneg (hsum a (Finset.mem_insert_self a s)) ih'
      (hnn a (Finset.mem_insert_self a s))
      (fun e => Finset.prod_nonneg fun i _ => hnn i.1 (Finset.mem_insert_of_mem i.2) _)
    refine hprod.congr fun ⟨k, e⟩ => ?_
    change g a k * ∏ i : s, g i.1 (e i) = ∏ i ∈ (insert a s).attach, g i.1 (eqv.symm (k, e) i)
    rw [Finset.attach_insert, Finset.prod_insert (by simp [ha])]
    simp only [eqv, Equiv.coe_fn_symm_mk, ↓reduceDIte]
    congr 1
    let emb : ↥s → ↥(insert a s) := fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
    have hemb : Function.Injective emb := fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥(insert a s) → ι) h)
    have himg : (∏ x ∈ s.attach.image emb, g x.1 (if h : x.1 = a then k else e ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩)) =
        ∏ x ∈ s.attach, g x.1 (e x) := by
      rw [Finset.prod_image (fun x _ y _ h => hemb h)]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [emb, ne_of_mem_of_not_mem i.2 ha]
    exact himg.symm

set_option maxHeartbeats 800000 in
lemma lseries_summable_of_prime_pow_bounds (f : ArithmeticFunction ℤ) (hf : f.IsMultiplicative)
    (hbd_all : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, |(f (p ^ k) : ℝ)| ≤ (k + 1 : ℝ) * (p : ℝ) ^ k)
    (hbd_large : ∀ {p : ℕ}, p.Prime → 2500 ≤ p → ∀ k : ℕ, |(f (p ^ k) : ℝ)| ≤ (52 * Real.sqrt p) ^ k)
    (s : ℂ) (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n : ℕ => (f n : ℂ)) s := by
  let σ : ℝ := s.re
  let ε : ℝ := (σ - 3 / 2) / 2
  have hε : 0 < ε := by dsimp [ε, σ]; linarith
  have hP_ex : ∃ P : ℕ, 2500 ≤ P ∧ ∀ p : ℕ, P ≤ p → (52 : ℝ) ≤ (p : ℝ) ^ ε := by
    have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ε) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop 52)
    exact ⟨max 2500 N, le_max_left _ _, fun p hp => hN p ((le_max_right _ _).trans hp)⟩
  obtain ⟨P, hP25, hP52⟩ := hP_ex
  obtain ⟨S, hS_mem⟩ : ∃ S : Finset ℕ, ∀ p, p ∈ S ↔ p < P ∧ p.Prime :=
    ⟨(Finset.range P).filter Nat.Prime, fun p => by simp⟩
  have hgood_bd : ∀ n : ℕ, n ≠ 0 → (∀ p ∈ n.primeFactors, P ≤ p) →
      |(f n : ℝ)| ≤ (n : ℝ) ^ (1 / 2 + ε) := by
    intro n hn hge
    have hfac : f n = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
      rw [Finsupp.prod, Nat.support_factorization]
      exact hf.map_prod _ _ fun p hp q hq hpq =>
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
    have hn_prod : (n : ℝ) ^ (1 / 2 + ε) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (1 / 2 + ε)) ^ n.factorization p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
      rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod,
        ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm,
        Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
    rw [hfac, Int.cast_prod, Finset.abs_prod, hn_prod]
    refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hle := hbd_large hpp (hP25.trans (hge p hp)) (n.factorization p)
    refine hle.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have h52 := hP52 p (hge p hp)
    rw [Real.rpow_add (Nat.cast_pos.mpr hpp.pos), ← Real.sqrt_eq_rpow]
    nlinarith [Real.sqrt_nonneg p]
  let g (p k : ℕ) : ℝ := (k + 1 : ℝ) * ((p : ℝ) ^ (1 - σ)) ^ k
  have hg_nn : ∀ p ∈ S, ∀ k, 0 ≤ g p k := fun p _ k => by dsimp [g]; positivity
  have hg_sum : ∀ p ∈ S, Summable (g p) := fun p hp => by
    have hpp : p.Prime := ((hS_mem p).mp hp).2
    have hr_pos : 0 ≤ (p : ℝ) ^ (1 - σ) := by positivity
    have hr_lt : (p : ℝ) ^ (1 - σ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by dsimp [σ]; linarith)
    have hnorm : ‖(p : ℝ) ^ (1 - σ)‖ < 1 := by rwa [Real.norm_of_nonneg hr_pos]
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have h0 := summable_geometric_of_lt_one hr_pos hr_lt
    simpa [g, add_mul, pow_one] using h1.add h0
  have hsum_bad := summable_finset_pi_prod S g hg_nn hg_sum
  have hsum_good : Summable (fun m : ℕ => ((m : ℝ) ^ (1 + ε))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsum_prod : Summable (fun x : ℕ × (S → ℕ) => ((x.1 : ℝ) ^ (1 + ε))⁻¹ * ∏ p : S, g p.1 (x.2 p)) :=
    Summable.mul_of_nonneg hsum_good hsum_bad (fun _ => by positivity)
      (fun e => Finset.prod_nonneg fun p _ => hg_nn p.1 p.2 _)
  let nBad (n : ℕ) : ℕ := ∏ p ∈ S, p ^ n.factorization p
  let Φ : {n : ℕ // n ≠ 0} → ℕ × (S → ℕ) := fun n => (n.1 / nBad n.1, fun p => n.1.factorization p.1)
  have hbad_dvd : ∀ n : ℕ, n ≠ 0 → nBad n ∣ n := by
    intro n hn
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization]
    have hsub : S.filter (fun p => p ∈ n.primeFactors) ⊆ n.primeFactors := fun _ hp => (Finset.mem_filter.mp hp).2
    have heq : nBad n = ∏ p ∈ S.filter (fun p => p ∈ n.primeFactors), p ^ n.factorization p := by
      dsimp [nBad]
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p ∈ n.primeFactors)]
      have h1 : ∏ p ∈ S.filter (fun p => p ∉ n.primeFactors), p ^ n.factorization p = 1 :=
        Finset.prod_eq_one fun p hp => by
          have : n.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization]; exact (Finset.mem_filter.mp hp).2)
          rw [this, pow_zero]
      rw [h1, mul_one]
    rw [heq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨m, hm⟩ ⟨n, hn⟩ heq
    have hdiv : m / nBad m = n / nBad n := congrArg Prod.fst heq
    have he : ∀ p : S, m.factorization p.1 = n.factorization p.1 := congrFun (congrArg Prod.snd heq)
    have hbd : nBad m = nBad n := Finset.prod_congr rfl fun p hp => by rw [he ⟨p, hp⟩]
    exact Subtype.ext (show m = n by
      rw [← Nat.mul_div_cancel' (hbad_dvd m hm), ← Nat.mul_div_cancel' (hbad_dvd n hn), hdiv, hbd])
  have hsum_nz : Summable (fun n : {n : ℕ // n ≠ 0} => ‖LSeries.term (fun k => (f k : ℂ)) s n.1‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ⟨n, hn⟩ => ?_)
      (hsum_prod.comp_injective hΦ_inj)
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_intCast, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    let m := n / nBad n
    have hmul_eq : nBad n * m = n := Nat.mul_div_cancel' (hbad_dvd n hn)
    have hm0 : m ≠ 0 := fun h0 => hn (by rw [← hmul_eq, h0, mul_zero])
    have hbad0 : nBad n ≠ 0 := fun h0 => hn (by rw [← hmul_eq, h0, zero_mul])
    have hm_good : ∀ p ∈ m.primeFactors, P ≤ p := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      by_contra hlt; push Not at hlt
      have hpS : p ∈ S := (hS_mem p).mpr ⟨hlt, hpp⟩
      have hfac_n : n.factorization p = (nBad n).factorization p + m.factorization p := by
        conv_lhs => rw [← hmul_eq]
        rw [Nat.factorization_mul hbad0 hm0, Finsupp.add_apply]
      have hfac_bad : (nBad n).factorization p = n.factorization p := by
        dsimp [nBad]
        rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ ((hS_mem q).mp hq).2.ne_zero),
          Finsupp.finsetSum_apply, Finset.sum_eq_single p]
        · rw [hpp.factorization_pow, Finsupp.single_eq_same]
        · intro q hq hqp
          rw [((hS_mem q).mp hq).2.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
        · intro h; exact absurd hpS h
      have hm_pos : 0 < m.factorization p := Nat.Prime.factorization_pos_of_dvd hpp hm0 (Nat.dvd_of_mem_primeFactors hp)
      omega
    have hcop : Nat.Coprime (nBad n) m := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hp1 : p ∣ nBad n := hpd.trans (Nat.gcd_dvd_left _ _)
      have hp2 : p ∣ m := hpd.trans (Nat.gcd_dvd_right _ _)
      have hgeP : P ≤ p := hm_good p (Nat.mem_primeFactors.mpr ⟨hpp, hp2, hm0⟩)
      obtain ⟨q, hqS, hpq⟩ := hpp.prime.exists_mem_finset_dvd hp1
      have hqp := (Nat.prime_dvd_prime_iff_eq hpp ((hS_mem q).mp hqS).2).mp (hpp.dvd_of_dvd_pow hpq)
      have hltP : q < P := ((hS_mem q).mp hqS).1
      omega
    have hL_split : |(f n : ℝ)| = |(f m : ℝ)| * |(f (nBad n) : ℝ)| := by
      conv_lhs => rw [← hmul_eq]
      rw [hf.2 hcop, Int.cast_mul, abs_mul, mul_comm]
    have hpow_split : (n : ℝ) ^ σ = (m : ℝ) ^ σ * (nBad n : ℝ) ^ σ := by
      conv_lhs => rw [← hmul_eq]
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_comm]
    have hsplit : |(f n : ℝ)| / (n : ℝ) ^ s.re =
        (|(f m : ℝ)| / (m : ℝ) ^ σ) * (|(f (nBad n) : ℝ)| / (nBad n : ℝ) ^ σ) := by
      rw [hL_split, show (n : ℝ) ^ s.re = (m : ℝ) ^ σ * (nBad n : ℝ) ^ σ from hpow_split,
        ← div_mul_div_comm]
    have hgood_step : |(f m : ℝ)| / (m : ℝ) ^ σ ≤ ((m : ℝ) ^ (1 + ε))⁻¹ := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hbd := hgood_bd m hm0 hm_good
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hm_pos _), ← Real.rpow_neg hm_pos.le,
        ← Real.rpow_add hm_pos, show -(1 + ε) + σ = 1 / 2 + ε by dsimp [ε, σ]; ring]
      exact hbd
    have hbad_step : |(f (nBad n) : ℝ)| / (nBad n : ℝ) ^ σ ≤ ∏ p : S, g p.1 (n.factorization p.1) := by
      have hLbad : f (nBad n) = ∏ p ∈ S, f (p ^ n.factorization p) :=
        hf.map_prod _ S fun p hp q hq hpq =>
          ((Nat.coprime_primes ((hS_mem p).mp hp).2 ((hS_mem q).mp hq).2).mpr hpq).pow _ _
      have hrbad : (nBad n : ℝ) ^ σ = ∏ p ∈ S, ((p : ℝ) ^ σ) ^ n.factorization p := by
        dsimp [nBad]
        rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm,
          Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
      rw [hLbad, Int.cast_prod, Finset.abs_prod, hrbad, ← Finset.prod_div_distrib, ← Finset.prod_coe_sort S]
      refine Finset.prod_le_prod (fun p _ => by positivity) fun p _ => ?_
      have hpp : p.1.Prime := ((hS_mem p.1).mp p.2).2
      have hbd := hbd_all hpp (n.factorization p.1)
      have hp_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hpp.pos
      calc |(f (p.1 ^ n.factorization p.1) : ℝ)| / ((p.1 : ℝ) ^ σ) ^ n.factorization p.1
          ≤ (n.factorization p.1 + 1 : ℝ) * (p.1 : ℝ) ^ n.factorization p.1 / ((p.1 : ℝ) ^ σ) ^ n.factorization p.1 :=
            div_le_div_of_nonneg_right hbd (by positivity)
        _ = g p.1 (n.factorization p.1) := by
            dsimp [g]
            rw [mul_div_assoc, ← div_pow, Real.rpow_sub hp_pos, Real.rpow_one]
    change |(f n : ℝ)| / (n : ℝ) ^ s.re ≤ ((m : ℝ) ^ (1 + ε))⁻¹ * ∏ p : S, g p.1 (n.factorization p.1)
    rw [hsplit]
    exact mul_le_mul hgood_step hbad_step (by positivity) (by positivity)
  rw [LSeriesSummable, ← summable_norm_iff]
  have hind : Summable (Set.indicator {n : ℕ | n ≠ 0} fun n => ‖LSeries.term (fun k => (f k : ℂ)) s n‖) :=
    (summable_subtype_iff_indicator (s := {n : ℕ | n ≠ 0})).mp hsum_nz
  refine hind.congr fun n => ?_
  by_cases hn : n = 0
  · simp [Set.indicator, hn]
  · simp [Set.indicator, hn]

end OMA.WeakBSDH4

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1.H1 :=
  fun E _ s hs => OMA.WeakBSDH4.lseries_summable_of_prime_pow_bounds _
    (OMA.WeakBSDH4.LFunction_isMultiplicative (E : WeierstrassCurve ℚ))
    (fun hp => (OMA.WeakBSDH4.LFunction_prime_pow_bounds (E : WeierstrassCurve ℚ) hp).1)
    (fun hp => (OMA.WeakBSDH4.LFunction_prime_pow_bounds (E : WeierstrassCurve ℚ) hp).2)
    s hs
