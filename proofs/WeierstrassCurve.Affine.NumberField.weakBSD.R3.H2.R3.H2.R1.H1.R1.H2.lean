import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H1_R1
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.ComputeDegree

/-!
Exact Hasse bound for elliptic curves over all finite fields via Manin's (1956) elementary proof
in general Weierstrass form over `F(X)[ω]`, and the resulting bound
`‖(E.LFunction n : ℂ)‖ ≤ C * n ^ (1 / 2 + ε)` over any number field `K`.
-/

namespace OMA_ExactHasseNF

open Finset
open WeierstrassCurve (Affine Δ b₂ b₄ b₆ b₈ map_b₂ map_b₄ map_b₆ map_b₈ map_Δ)

section ManinHasseAllChar

open Polynomial FiniteField
open EuclideanDomain (gcdA gcdB gcd_eq_gcd_ab)
open Affine (Point addX slope negY)
open QuadraticAlgebra (re im omega re_add re_sub re_mul im_add im_sub im_mul
  omega_re omega_im re_zero im_zero)
open RatFunc (algebraMap_X algebraMap_C algebraMap_ne_zero algebraMap_injective
  num_div_denom denom_ne_zero isCoprime_num_denom)

variable {F : Type*} [Field F]

noncomputable abbrev rf : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F)
noncomputable def gp (W : Affine F) : F[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆
noncomputable def hp (W : Affine F) : F[X] := C W.a₁ * X + C W.a₃
abbrev QFun (W : Affine F) := QuadraticAlgebra (RatFunc F) (rf (gp W)) (-rf (hp W))
abbrev QFact (W : Affine F) : Prop := ∀ r : RatFunc F, r ^ 2 ≠ rf (gp W) + (-rf (hp W)) * r
noncomputable abbrev WL (W : Affine F) [Fact (QFact W)] : Affine (QFun W) := W.baseChange (QFun W)
noncomputable abbrev ιQ (W : Affine F) : RatFunc F →+* QFun W := algebraMap (RatFunc F) (QFun W)
noncomputable abbrev ιP (W : Affine F) : F[X] →+* QFun W := (ιQ W).comp rf

lemma qfun_re_ι (W : Affine F) (r : RatFunc F) : (ιQ W r).re = r := rfl
lemma qfun_re_ιP (W : Affine F) (p : F[X]) : (ιP W p).re = rf p := rfl
lemma qfun_im_ιP (W : Affine F) (p : F[X]) : (ιP W p).im = 0 := rfl
lemma ιP_X (W : Affine F) : ιP W X = ιQ W RatFunc.X := by simp [ιP, algebraMap_X]
lemma qfun_re_lin (W : Affine F) (a b : F[X]) : (ιP W a + ιP W b * omega).re = rf a := by
  rw [re_add, re_mul, qfun_re_ιP, qfun_im_ιP, omega_re]; ring
lemma qfun_im_lin (W : Affine F) (a b : F[X]) : (ιP W a + ιP W b * omega).im = rf b := by
  rw [im_add, im_mul, qfun_re_ιP, qfun_im_ιP, qfun_im_ιP, omega_re, omega_im]; ring

lemma rdeg_cop {a b : F[X]} (hb : b ≠ 0) (hc : IsCoprime a b) :
    let x : RatFunc F := rf a / rf b
    max x.num.natDegree x.denom.natDegree = max a.natDegree b.natDegree := by
  intro x; have hd := denom_ne_zero x
  have hcr : a * x.denom = x.num * b := algebraMap_injective F <| by
    have hx : rf a / rf b = rf x.num / rf x.denom := (num_div_denom x).symm
    rw [map_mul, map_mul]; field_simp [algebraMap_ne_zero hb, algebraMap_ne_zero hd] at hx; linear_combination hx
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd (hc.symm.dvd_of_dvd_mul_left ⟨x.num, by linear_combination hcr⟩)
    ((isCoprime_num_denom x).symm.dvd_of_dvd_mul_left ⟨a, by linear_combination -hcr⟩)
  have hu0 := natDegree_eq_zero_of_isUnit u.isUnit
  have ha : a * (u : F[X]) = x.num := mul_right_cancel₀ hd (by rw [mul_right_comm, hcr, ← hu]; ring)
  rw [show x.denom.natDegree = b.natDegree by rw [← hu, natDegree_mul hb u.ne_zero, hu0, add_zero],
    show x.num.natDegree = a.natDegree by by_cases h : a = 0 <;> simp [← ha, h, natDegree_mul, u.ne_zero, hu0]]

lemma deg_mul3 (a b c d : F[X]) (hb : b ≠ 0) (hd : d ≠ 0) :
    max (b * d).natDegree (max (a * d + c * b).natDegree (a * c).natDegree) = max a.natDegree b.natDegree + max c.natDegree d.natDegree := by
  refine le_antisymm (max_le (natDegree_mul_le.trans (by omega))
    (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))))
      (natDegree_mul_le.trans (by omega)))) ?_
  have aux (p q r s : F[X]) (hq : q ≠ 0) (h1 : p.natDegree ≤ q.natDegree) (h2 : s.natDegree < r.natDegree) :
      q.natDegree + r.natDegree ≤ max (q * s).natDegree (max (p * s + r * q).natDegree (p * r).natDegree) := by
    have hr : r ≠ 0 := fun h0 ↦ by simp [h0] at h2
    by_cases he : p ≠ 0 ∧ p.natDegree = q.natDegree
    · rw [← he.2, ← natDegree_mul he.1 hr]; omega
    · have hlt : (p * s).natDegree < (r * q).natDegree := by
        rw [natDegree_mul hr hq]; by_cases h : p = 0
        · simp [h]; omega
        · exact natDegree_mul_le.trans_lt (by omega)
      rw [add_comm, ← natDegree_mul hr hq, ← natDegree_add_eq_right_of_natDegree_lt hlt]; omega
  by_cases h1 : a.natDegree ≤ b.natDegree <;> by_cases h2 : c.natDegree ≤ d.natDegree
  · rw [max_eq_right h1, max_eq_right h2, ← natDegree_mul hb hd]; omega
  · rw [max_eq_right h1, max_eq_left (by omega)]; exact aux a b c d hb h1 (by omega)
  · rw [max_eq_left (by omega), max_eq_right h2, add_comm]; simpa [add_comm, mul_comm] using aux c d a b hd h2 (by omega)
  · rw [max_eq_left (by omega), max_eq_left (by omega), ← natDegree_mul (fun h0 ↦ by simp [h0] at h1) (fun h0 ↦ by simp [h0] at h2)]; omega

lemma cop3 (a₁ b₁ a₂ b₂ : F[X]) (h1 : IsCoprime a₁ b₁) (h2 : IsCoprime a₂ b₂) (π : F[X]) (hπ : Irreducible π) :
    ¬ (π ∣ b₁ * b₂ ∧ π ∣ a₁ * b₂ + a₂ * b₁ ∧ π ∣ a₁ * a₂) := by
  rintro ⟨hb, hs, ha⟩; have hp := hπ.prime
  have k {p q : F[X]} (hc : IsCoprime p q) (h1 : π ∣ p) (h2 : π ∣ q) : False :=
    hπ.not_isUnit (isUnit_of_dvd_one (by obtain ⟨u, v, huv⟩ := hc; exact huv ▸ dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2 v)))
  rcases hp.dvd_or_dvd hb with h | h <;> rcases hp.dvd_or_dvd ha with h' | h'
  · exact k h1 h' h
  · rcases hp.dvd_or_dvd (show π ∣ a₁ * b₂ by simpa using dvd_sub hs (dvd_mul_of_dvd_left h' b₁)) with h1' | h2'
    · exact k h1 h1' h
    · exact k h2 h' h2'
  · rcases hp.dvd_or_dvd (show π ∣ a₂ * b₁ by simpa using dvd_sub hs (dvd_mul_of_dvd_left h' b₂)) with h2' | h1'
    · exact k h2 h2' h
    · exact k h1 h' h1'
  · exact k h2 h' h

lemma cop_dvd_of_mul [DecidableEq F] {p q r p' q' r' : F[X]} (hp : p ≠ 0)
    (hcop : ∀ π, Irreducible π → ¬ (π ∣ p ∧ π ∣ q ∧ π ∣ r))
    (h1 : p' * q = q' * p) (h2 : p' * r = r' * p) : p ∣ p' := by
  let gq := EuclideanDomain.gcd q r; let g := EuclideanDomain.gcd p gq
  have hu : IsUnit g := by
    by_contra hnu
    have hg0 : g ≠ 0 := fun h0 ↦ hp (by have := EuclideanDomain.gcd_dvd_left p gq; dsimp only [g] at h0; rwa [h0, zero_dvd_iff] at this)
    obtain ⟨π, hπ, hd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg0
    exact hcop π hπ ⟨hd.trans (EuclideanDomain.gcd_dvd_left _ _),
      (hd.trans (EuclideanDomain.gcd_dvd_right _ _)).trans (EuclideanDomain.gcd_dvd_left _ _),
      (hd.trans (EuclideanDomain.gcd_dvd_right _ _)).trans (EuclideanDomain.gcd_dvd_right _ _)⟩
  obtain ⟨β, hβ⟩ := isUnit_iff_exists_inv.mp hu; let gb := gcdB p gq
  refine ⟨β * (p' * gcdA p gq + gb * (q' * gcdA q r + r' * gcdB q r)), ?_⟩
  linear_combination -p' * hβ + β * p' * gcd_eq_gcd_ab p gq + β * p' * gb * gcd_eq_gcd_ab q r +
    β * gb * gcdA q r * h1 + β * gb * gcdB q r * h2

lemma bezout_delta {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x : R) :
    (12 * x ^ 3 - W.b₂ * x ^ 2 - 10 * W.b₄ * x + W.b₂ * W.b₄ - 27 * W.b₆) *
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) +
      (-48 * x ^ 2 - 8 * W.b₂ * x + W.b₂ ^ 2 - 32 * W.b₄) *
        (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) = W.Δ := by
  dsimp only [Δ, b₂, b₄, b₆, b₈]; ring

noncomputable def dstS (W : Affine F) (a b : F[X]) : F[X] :=
  2 * a * X * (a + X * b) + C W.b₂ * a * b * X + C W.b₄ * b * (a + X * b) + C W.b₆ * b ^ 2
noncomputable def dstT (W : Affine F) (a b : F[X]) : F[X] :=
  (a * X) ^ 2 - C W.b₄ * a * b * X - C W.b₆ * b * (a + X * b) - C W.b₈ * b ^ 2

lemma dst_cop_gen (W : Affine F) [W.IsElliptic] (a b : F[X]) (hc : IsCoprime a b) (π : F[X]) (hπ : Irreducible π) :
    ¬ (π ∣ (a - X * b) ^ 2 ∧ π ∣ dstS W a b ∧ π ∣ dstT W a b) := by
  rintro ⟨hD, hS, hT⟩; have := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let K := F[X] ⧸ Ideal.span {π}; let _ : Field K := Ideal.Quotient.field _; let φ : F[X] →+* K := Ideal.Quotient.mk _
  have hk {q : F[X]} (h : π ∣ q) : φ q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  have hΔ : φ (C W.Δ) ≠ 0 := fun h0 ↦ by have := congrArg (φ ∘ C) (mul_inv_cancel₀ (W.coe_Δ' ▸ W.Δ'.ne_zero)); simp [h0] at this
  have hab : φ a = φ X * φ b := sub_eq_zero.mp (by simpa using hk hD)
  have hb0 : φ b ≠ 0 := fun h0 ↦ by obtain ⟨u, v, huv⟩ := hc; have := congrArg φ huv; simp [hab, h0] at this
  let W' := W.map (φ.comp C)
  have hS0 : 4 * φ X ^ 3 + W'.b₂ * φ X ^ 2 + 2 * W'.b₄ * φ X + W'.b₆ = 0 :=
    (mul_eq_zero.mp (show φ b ^ 2 * _ = 0 by
      have h := hk hS; simp only [dstS, map_add, map_mul, map_pow, map_ofNat] at h
      dsimp only [W']; rw [W.map_b₂, W.map_b₄, W.map_b₆]; rw [hab] at h; linear_combination h)).resolve_left (pow_ne_zero 2 hb0)
  have hT0 : φ X ^ 4 - W'.b₄ * φ X ^ 2 - 2 * W'.b₆ * φ X - W'.b₈ = 0 :=
    (mul_eq_zero.mp (show φ b ^ 2 * _ = 0 by
      have h := hk hT; simp only [dstT, map_sub, map_add, map_mul, map_pow] at h
      dsimp only [W']; rw [W.map_b₄, W.map_b₆, W.map_b₈]; rw [hab] at h; linear_combination h)).resolve_left (pow_ne_zero 2 hb0)
  have hbz := bezout_delta W' (φ X); rw [hS0, hT0, mul_zero, mul_zero, add_zero, W.map_Δ] at hbz; exact hΔ hbz.symm

lemma dst_deg_gen (W : Affine F) (a b : F[X]) (hb : b ≠ 0) :
    max ((a - X * b) ^ 2).natDegree (max (dstS W a b).natDegree (dstT W a b).natDegree) = 2 * max a.natDegree b.natDegree + 2 := by
  let d := max a.natDegree b.natDegree
  have hl {p q : F[X]} {k} (h1 : p.natDegree ≤ k) (h2 : q.natDegree ≤ k) : (p + q).natDegree ≤ k := (natDegree_add_le _ _).trans (max_le h1 h2)
  have hs {p q : F[X]} {k} (h1 : p.natDegree ≤ k) (h2 : q.natDegree ≤ k) : (p - q).natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le h1 h2)
  have hcm (c : F) {p : F[X]} {k} (h : p.natDegree ≤ k) : (C c * p).natDegree ≤ k := (natDegree_C_mul_le c p).trans h
  have hxb : (X * b).natDegree = b.natDegree + 1 := by rw [natDegree_mul X_ne_zero hb, natDegree_X, add_comm]
  have hp : (a + X * b).natDegree ≤ d + 1 := hl (by omega) (by omega)
  have hax : (a * X).natDegree ≤ d + 1 := natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have habx : (a * b * X).natDegree ≤ 2 * d + 1 := natDegree_mul_le.trans (by rw [natDegree_X]; have : (a * b).natDegree ≤ 2 * d := natDegree_mul_le.trans (by omega); omega)
  have hbp : (b * (a + X * b)).natDegree ≤ 2 * d + 1 := natDegree_mul_le.trans (by omega)
  have hb2 : (b ^ 2).natDegree ≤ 2 * d := by rw [natDegree_pow]; omega
  have hcab (c : F) : (C c * a * b * X).natDegree ≤ 2 * d + 1 := by rw [show C c * a * b * X = C c * (a * b * X) by ring]; exact hcm c habx
  have hcb (c : F) : (C c * b * (a + X * b)).natDegree ≤ 2 * d + 1 := by rw [mul_assoc]; exact hcm c hbp
  have hDle : ((a - X * b) ^ 2).natDegree ≤ 2 * d + 2 := by rw [natDegree_pow]; have := hs (p := a) (q := X * b) (k := d + 1) (by omega) (by omega); omega
  have hSle : (dstS W a b).natDegree ≤ 2 * d + 2 :=
    hl (hl (hl (by rw [show 2 * a * X * (a + X * b) = C 2 * ((a * X) * (a + X * b)) by rw [map_ofNat]; ring]; exact hcm 2 (natDegree_mul_le.trans (by omega)))
      ((hcab _).trans (by omega))) ((hcb _).trans (by omega))) (hcm _ (by omega))
  have hTle : (dstT W a b).natDegree ≤ 2 * d + 2 :=
    hs (hs (hs (by rw [natDegree_pow]; omega) ((hcab _).trans (by omega))) ((hcb _).trans (by omega))) (hcm _ (by omega))
  refine le_antisymm (max_le hDle (max_le hSle hTle)) ?_
  by_cases hlt : b.natDegree < a.natDegree
  · have ha0 : a ≠ 0 := fun h0 ↦ by simp [h0] at hlt
    have ls {p q : F[X]} {n} (h1 : p.natDegree = n) (h2 : q.natDegree < n) : (p - q).natDegree = n := by
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg]; omega), h1]
    have hT : (dstT W a b).natDegree = 2 * a.natDegree + 2 :=
      ls (ls (ls (by rw [natDegree_pow, natDegree_mul ha0 X_ne_zero, natDegree_X]; omega)
        ((hcab _).trans_lt (by omega))) ((hcb _).trans_lt (by omega))) ((hcm _ hb2).trans_lt (by omega))
    rw [max_eq_left (by omega)]; omega
  · have hD : ((a - X * b) ^ 2).natDegree = 2 * b.natDegree + 2 := by
      rw [natDegree_pow, sub_eq_add_neg, natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_neg]; omega), natDegree_neg, hxb]; omega
    rw [max_eq_right (by omega)]; omega

lemma gp_deg (W : Affine F) : (gp W).natDegree = 3 := by dsimp only [gp]; compute_degree!
lemma hp_deg (W : Affine F) : (hp W).natDegree ≤ 1 := by dsimp only [hp]; compute_degree!

lemma quad_irred (W : Affine F) : ∀ r : RatFunc F, r ^ 2 ≠ rf (gp W) + (-rf (hp W)) * r := by
  intro r hr; have hb := denom_ne_zero r; have hg := gp_deg W; have hh := hp_deg W
  have hpeq : r.num ^ 2 + hp W * r.num * r.denom = gp W * r.denom ^ 2 := algebraMap_injective F <| by
    rw [← num_div_denom r] at hr; simp only [map_add, map_mul, map_pow]
    change rf r.num ^ 2 + rf (hp W) * rf r.num * rf r.denom = rf (gp W) * rf r.denom ^ 2
    field_simp [algebraMap_ne_zero hb] at hr; linear_combination hr
  have hrhs : (gp W * r.denom ^ 2).natDegree = 2 * r.denom.natDegree + 3 := by
    rw [natDegree_mul (fun h0 ↦ by simp [h0] at hg) (pow_ne_zero 2 hb), hg, natDegree_pow]; omega
  have : (hp W * r.num).natDegree ≤ (hp W).natDegree + r.num.natDegree := natDegree_mul_le
  have : (hp W * r.num * r.denom).natDegree ≤ (hp W * r.num).natDegree + r.denom.natDegree := natDegree_mul_le
  by_cases hle : r.num.natDegree ≤ r.denom.natDegree + 1
  · have := (natDegree_add_le (r.num ^ 2) (hp W * r.num * r.denom)).trans (max_le (by rw [natDegree_pow]; omega) (by omega : _ ≤ 2 * r.denom.natDegree + 2))
    rw [hpeq, hrhs] at this; omega
  · have : (r.num ^ 2 + hp W * r.num * r.denom).natDegree = 2 * r.num.natDegree := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_pow]; omega), natDegree_pow]
    rw [hpeq, hrhs] at this; omega

lemma a1_or_a3_ne_zero_of_two_eq_zero (W : Affine F) [W.IsElliptic] (h2 : (2 : F) = 0) : W.a₁ ≠ 0 ∨ W.a₃ ≠ 0 := by
  by_contra h; push Not at h; rcases h with ⟨h1, h3⟩; apply W.coe_Δ' ▸ W.Δ'.ne_zero
  have hb2 : W.b₂ = 0 := by dsimp only [b₂]; rw [h1]; linear_combination 2 * W.a₂ * h2
  have hb4 : W.b₄ = 0 := by dsimp only [b₄]; rw [h1, h3]; linear_combination W.a₄ * h2
  have hb6 : W.b₆ = 0 := by dsimp only [b₆]; rw [h3]; linear_combination 2 * W.a₆ * h2
  dsimp only [Δ]; rw [hb2, hb4, hb6]; ring

lemma qfun_field_facts (W : Affine F) : Fact (QFact W) := ⟨quad_irred W⟩

noncomputable def σQ (W : Affine F) : QFun W →ₐ[F] QFun W where
  toFun := star; map_one' := star_one _; map_mul' x y := by rw [star_mul, mul_comm]
  map_zero' := star_zero _; map_add' := star_add
  commutes' c := by change star (QuadraticAlgebra.C (algebraMap F (RatFunc F) c) : QFun W) = QuadraticAlgebra.C _; ext <;> simp

lemma qfun_hp_ne_zero (W : Affine F) [W.IsElliptic] (h2 : (2 : F) = 0) : rf (hp W) ≠ 0 := fun h0 ↦ by
  have hp0 : hp W = 0 := algebraMap_injective F (by rw [map_zero]; exact h0)
  rcases a1_or_a3_ne_zero_of_two_eq_zero W h2 with ha | ha
  · exact ha (by have := congrArg (·.coeff 1) hp0; simpa [hp] using this)
  · exact ha (by have := congrArg (·.coeff 0) hp0; simpa [hp] using this)

lemma qfun_σ_fix (W : Affine F) [W.IsElliptic] (x : QFun W) (hx : σQ W x = x) : x = ιQ W x.re := by
  have him : x.im = 0 := by
    have h1 : x.im + x.im = 0 := by have := congrArg im hx; rw [show (σQ W x).im = -x.im from rfl] at this; linear_combination -this
    by_cases h2 : (2 : F) = 0
    · have hre := congrArg re hx; rw [show (σQ W x).re = x.re + (-rf (hp W)) * x.im from rfl] at hre
      exact (mul_eq_zero.mp (show (-rf (hp W)) * x.im = 0 by linear_combination hre)).resolve_left (neg_ne_zero.mpr (qfun_hp_ne_zero W h2))
    · exact (mul_eq_zero.mp (show (2 : RatFunc F) * x.im = 0 by linear_combination h1)).resolve_left
        fun h0 ↦ h2 (C_injective (algebraMap_injective F (by rw [map_ofNat, map_ofNat, map_zero, map_zero]; exact h0)))
  ext <;> simp [ιQ, him]

lemma qfun_ω_sq (W : Affine F) : (omega : QFun W) ^ 2 + ιP W (hp W) * omega = ιP W (gp W) := by
  dsimp only [ιP, ιQ, RingHom.comp_apply]; rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_neg]; ring

lemma qfun_hh_eq (W : Affine F) [Fact (QFact W)] : ιP W (hp W) = (WL W).a₁ * ιQ W RatFunc.X + (WL W).a₃ := by
  simp only [hp, map_add, map_mul, ιP_X]; rfl

lemma qfun_hg_eq (W : Affine F) [Fact (QFact W)] :
    ιP W (gp W) = ιQ W RatFunc.X ^ 3 + (WL W).a₂ * ιQ W RatFunc.X ^ 2 + (WL W).a₄ * ιQ W RatFunc.X + (WL W).a₆ := by
  simp only [gp, map_add, map_mul, map_pow, ιP_X]; rfl

lemma qfun_I_ns (W : Affine F) [W.IsElliptic] [Fact (QFact W)] : (WL W).Nonsingular (ιQ W RatFunc.X) omega := by
  have : (WL W).IsElliptic := ⟨by change IsUnit (W.map (algebraMap F (QFun W))).Δ; rw [W.map_Δ]; exact (W.coe_Δ' ▸ W.Δ'.isUnit).map _⟩
  exact (WL W).equation_iff_nonsingular.mp <| by rw [(WL W).equation_iff]; linear_combination qfun_ω_sq W - omega * qfun_hh_eq W + qfun_hg_eq W

noncomputable def Ipt (W : Affine F) [W.IsElliptic] [Fact (QFact W)] : (WL W).Point := .some (ιQ W RatFunc.X) omega (qfun_I_ns W)

noncomputable def pdeg (W : Affine F) [Fact (QFact W)] : (WL W).Point → ℕ
  | .zero => 0
  | .some x _ _ => max x.re.num.natDegree x.re.denom.natDegree

lemma pdeg_neg (W : Affine F) [Fact (QFact W)] [DecidableEq (QFun W)] (Q : (WL W).Point) : pdeg W (-Q) = pdeg W Q := by
  cases Q with
  | zero => change pdeg W (-0) = pdeg W 0; rw [neg_zero]
  | some _ _ _ => dsimp only [pdeg]; rw [Point.neg_some]

lemma pdeg_I (W : Affine F) [W.IsElliptic] [Fact (QFact W)] : pdeg W (Ipt W) = 1 := by
  dsimp only [pdeg, Ipt]; rw [qfun_re_ι, show RatFunc.X = rf X / rf (1 : F[X]) by simp [algebraMap_X], rdeg_cop one_ne_zero isCoprime_one_right]; simp

lemma σQ_Ipt (W : Affine F) [W.IsElliptic] [Fact (QFact W)] [DecidableEq (QFun W)] : Point.map (σQ W) (Ipt W) = -Ipt W := by
  dsimp only [Ipt]; rw [Point.map_some, Point.neg_some]; congr 1
  · ext <;> simp [σQ, ιQ]
  · have hst : σQ W (omega : QFun W) = -omega - ιP W (hp W) := by ext <;> simp [σQ, ιP, ιQ]
    dsimp only [negY]; rw [hst, qfun_hh_eq]; ring

lemma X_pow_card_sub_X_prod [Fintype F] [DecidableEq F] : (X ^ Fintype.card F - X : F[X]) = ∏ x₀ : F, (X - C x₀) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hmon : (X ^ Fintype.card F - X : F[X]).Monic := (monic_X_pow _).sub_of_left (by rw [degree_X, degree_X_pow]; exact_mod_cast hq)
  simpa [FiniteField.roots_X_pow_card_sub_X] using
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq F hq]; rfl)).symm

noncomputable def powRec (g h : F[X]) : ℕ → F[X] × F[X]
  | 0 => (1, 0)
  | k + 1 => let ab := powRec g h k; (g * ab.2, ab.1 - h * ab.2)

lemma powRec_ring {R : Type*} [CommRing R] (φ : F[X] →+* R) (g h : F[X]) (y : R)
    (hy : y ^ 2 + φ h * y = φ g) (k : ℕ) :
    y ^ k = φ (powRec g h k).1 + φ (powRec g h k).2 * y := by
  induction k with
  | zero => simp [powRec]
  | succ k ih => rw [pow_succ, ih]; dsimp only [powRec]; simp only [map_sub, map_mul]; linear_combination φ (powRec g h k).2 * hy

lemma cop_g2_f2 (W : Affine F) [W.IsElliptic] :
    IsCoprime (X ^ 4 - C W.b₄ * X ^ 2 - 2 * C W.b₆ * X - C W.b₈)
      (4 * X ^ 3 + C W.b₂ * X ^ 2 + 2 * C W.b₄ * X + C W.b₆) := by
  let f₂ : F[X] := 4 * X ^ 3 + C W.b₂ * X ^ 2 + 2 * C W.b₄ * X + C W.b₆
  let g₂ : F[X] := X ^ 4 - C W.b₄ * X ^ 2 - 2 * C W.b₆ * X - C W.b₈
  let u := -48 * X ^ 2 - 8 * C W.b₂ * X + C (W.b₂ ^ 2 - 32 * W.b₄)
  let v := 12 * X ^ 3 - C W.b₂ * X ^ 2 - 10 * C W.b₄ * X + C (W.b₂ * W.b₄ - 27 * W.b₆)
  have hbz : v * f₂ + u * g₂ = C W.Δ := by
    have h1 := bezout_delta (W.map C) X
    rw [W.map_b₂ C, W.map_b₄ C, W.map_b₆ C, W.map_b₈ C, W.map_Δ C] at h1
    dsimp only [u, v, f₂, g₂]; rw [← h1]; simp only [map_sub, map_mul, map_pow, map_ofNat]; ring
  refine ⟨C W.Δ⁻¹ * u, C W.Δ⁻¹ * v, ?_⟩
  calc C W.Δ⁻¹ * u * g₂ + C W.Δ⁻¹ * v * f₂ = C W.Δ⁻¹ * (v * f₂ + u * g₂) := by ring
    _ = 1 := by rw [hbz, ← map_mul, inv_mul_cancel₀ (W.coe_Δ' ▸ W.Δ'.ne_zero), map_one]

lemma qfun_den_ne (W : Affine F) [W.IsElliptic] : 2 * (omega : QFun W) + ιP W (hp W) ≠ 0 := fun h0 ↦ by
  have h0' : ιP W (hp W) + ιP W 2 * omega = 0 := by rw [map_ofNat]; linear_combination h0
  have h20 : (2 : RatFunc F) = 0 := by have := congrArg im h0'; rw [qfun_im_lin, map_ofNat] at this; exact this
  have hh0 : rf (hp W) = 0 := by have := congrArg re h0'; rw [qfun_re_lin] at this; exact this
  exact qfun_hp_ne_zero W (C_injective (algebraMap_injective F (by rw [map_ofNat, map_ofNat, map_zero, map_zero]; exact h20))) hh0

lemma weier_2x {L : Type*} [Field L] (E : Affine L) {x y : L} (he : E.Equation x y)
    (hden : 2 * y + E.a₁ * x + E.a₃ ≠ 0) :
    E.addX x x ((3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (2 * y + E.a₁ * x + E.a₃)) =
      (x ^ 4 - E.b₄ * x ^ 2 - 2 * E.b₆ * x - E.b₈) / (4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆) := by
  rw [E.equation_iff] at he; set d := 2 * y + E.a₁ * x + E.a₃; set n := 3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y
  have h1 : d ^ 2 = 4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ := by dsimp only [d, b₂, b₄, b₆]; linear_combination 4 * he
  rw [Affine.addX, ← h1, eq_div_iff (pow_ne_zero 2 hden)]
  have hc : ((n / d) ^ 2 + E.a₁ * (n / d) - E.a₂ - x - x) * d ^ 2 = n ^ 2 + E.a₁ * n * d - (E.a₂ + 2 * x) * d ^ 2 := by field_simp [hden]; ring
  rw [hc]; dsimp only [n, d, b₄, b₆, b₈]; linear_combination -(E.a₁ ^ 2 + 4 * E.a₂ + 8 * x) * he

lemma wl_b (W : Affine F) [Fact (QFact W)] :
    (WL W).b₂ = ιP W (C W.b₂) ∧ (WL W).b₄ = ιP W (C W.b₄) ∧ (WL W).b₆ = ιP W (C W.b₆) ∧ (WL W).b₈ = ιP W (C W.b₈) :=
  ⟨W.map_b₂ _, W.map_b₄ _, W.map_b₆ _, W.map_b₈ _⟩

lemma pdeg_2I (W : Affine F) [W.IsElliptic] [Fact (QFact W)] [DecidableEq (QFun W)] : pdeg W (Ipt W + Ipt W) = 4 := by
  let f₂ : F[X] := 4 * X ^ 3 + C W.b₂ * X ^ 2 + 2 * C W.b₄ * X + C W.b₆
  let g₂ : F[X] := X ^ 4 - C W.b₄ * X ^ 2 - 2 * C W.b₆ * X - C W.b₈
  let E := WL W; let x := ιQ W RatFunc.X; obtain ⟨hb2, hb4, hb6, hb8⟩ := wl_b W
  have hcop2 : IsCoprime g₂ f₂ := cop_g2_f2 W; have hg2d : g₂.natDegree = 4 := by dsimp only [g₂]; compute_degree!
  have hf2d : f₂.natDegree ≤ 3 := by dsimp only [f₂]; compute_degree!
  have hf2_ne : f₂ ≠ 0 := fun h0 ↦ by rw [h0, isCoprime_zero_right] at hcop2; have := natDegree_eq_zero_of_isUnit hcop2; omega
  have hden : 2 * (omega : QFun W) + E.a₁ * x + E.a₃ ≠ 0 := fun h0 ↦ qfun_den_ne W (by linear_combination h0 + qfun_hh_eq W)
  have h2Y : (omega : QFun W) ≠ E.negY x omega := fun h ↦ hden (by dsimp only [negY] at h; linear_combination h)
  obtain ⟨y₂, h₂, hadd⟩ : ∃ y₂ h₂, Ipt W + Ipt W = .some (E.addX x x (E.slope x x omega omega)) y₂ h₂ := ⟨_, _, Point.add_some (fun h' ↦ h2Y h'.2)⟩
  have hf2_eq : ιP W f₂ = 4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ := by rw [hb2, hb4, hb6]; simp only [f₂, map_add, map_mul, map_pow, map_ofNat, ιP_X]; rfl
  have hg2_eq : ιP W g₂ = x ^ 4 - E.b₄ * x ^ 2 - 2 * E.b₆ * x - E.b₈ := by rw [hb4, hb6, hb8]; simp only [g₂, map_sub, map_mul, map_pow, map_ofNat, ιP_X]; rfl
  have hx2 : E.addX x x (E.slope x x omega omega) = ιQ W (rf g₂ / rf f₂) := by
    rw [Affine.slope_of_Y_ne rfl h2Y, show (omega : QFun W) - E.negY x omega = 2 * omega + E.a₁ * x + E.a₃ by dsimp only [negY]; ring,
      weier_2x E (qfun_I_ns W).1 hden, map_div₀]; exact congrArg₂ (· / ·) hg2_eq.symm hf2_eq.symm
  rw [hadd]; dsimp only [pdeg]; rw [hx2, qfun_re_ι, rdeg_cop hf2_ne hcop2]; omega

lemma qfun_sum_prod {L : Type*} [Field L] [DecidableEq L] (E : Affine L)
    {x₁ y₁ x₂ y₂ : L} (he1 : E.Equation x₁ y₁) (he2 : E.Equation x₂ y₂) (hne : x₁ ≠ x₂) :
    let x₃ := E.addX x₁ x₂ (E.slope x₁ x₂ y₁ y₂)
    let x₄ := E.addX x₁ x₂ (E.slope x₁ x₂ y₁ (E.negY x₂ y₂))
    (x₁ - x₂) ^ 2 * (x₃ + x₄) = 2 * x₁ * x₂ * (x₁ + x₂) + E.b₂ * x₁ * x₂ + E.b₄ * (x₁ + x₂) + E.b₆ ∧
    (x₁ - x₂) ^ 2 * (x₃ * x₄) = x₁ ^ 2 * x₂ ^ 2 - E.b₄ * x₁ * x₂ - E.b₆ * (x₁ + x₂) - E.b₈ := by
  intro x₃ x₄; let D := x₁ - x₂; have hdL : D ≠ 0 := sub_ne_zero.mpr hne
  have hM (y : L) : D ^ 2 * E.addX x₁ x₂ (E.slope x₁ x₂ y₁ y) = (y₁ - y) ^ 2 + E.a₁ * (y₁ - y) * D - (E.a₂ + x₁ + x₂) * D ^ 2 := by
    dsimp only [addX, D]; rw [Affine.slope_of_X_ne hne]; field_simp [hdL]; ring
  have hM3 : D ^ 2 * x₃ = _ := hM y₂; have hM4 : D ^ 2 * x₄ = _ := hM (E.negY x₂ y₂)
  rw [E.equation_iff] at he1 he2; refine ⟨by dsimp only [D, negY, b₂, b₄, b₆] at hM3 hM4 ⊢; linear_combination hM3 + hM4 + 2 * he1 + 2 * he2, ?_⟩
  dsimp only [negY, b₄, b₆, b₈] at hM4 ⊢; refine mul_left_cancel₀ (pow_ne_zero 2 hdL) ?_
  rw [show D ^ 2 * (D ^ 2 * (x₃ * x₄)) = (D ^ 2 * x₃) * (D ^ 2 * x₄) by ring, hM3, hM4]
  let g1 := x₁ ^ 3 + E.a₂ * x₁ ^ 2 + E.a₄ * x₁ + E.a₆; let g2 := x₂ ^ 3 + E.a₂ * x₂ ^ 2 + E.a₄ * x₂ + E.a₆
  let h1 := E.a₁ * x₁ + E.a₃; let h2 := E.a₁ * x₂ + E.a₃; let M := g1 + g2 - (E.a₂ + x₁ + x₂) * D ^ 2
  let U₁ := 2 * y₁ * y₂ + h2 * y₁ + h1 * y₂; let U₂ := 2 * y₁ * (-y₂ - h2) + h2 * y₁ + h1 * (-y₂ - h2)
  have hA : (y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * D - (E.a₂ + x₁ + x₂) * D ^ 2 = M - U₁ := by dsimp only [D, M, U₁, g1, g2, h1, h2]; linear_combination he1 + he2
  have hB : (y₁ - (-y₂ - E.a₁ * x₂ - E.a₃)) ^ 2 + E.a₁ * (y₁ - (-y₂ - E.a₁ * x₂ - E.a₃)) * D - (E.a₂ + x₁ + x₂) * D ^ 2 = M - U₂ := by dsimp only [D, M, U₂, g1, g2, h1, h2]; linear_combination he1 + he2
  have hUs : U₁ + U₂ = -h1 * h2 := by dsimp only [U₁, U₂]; ring
  have hUp : U₁ * U₂ = -h2 ^ 2 * g1 - (4 * g1 + h1 ^ 2) * g2 := by
    dsimp only [U₁, U₂, g1, g2, h1, h2]; linear_combination -h2 ^ 2 * he1 - (4 * y₁ ^ 2 + 4 * h1 * y₁ + h1 ^ 2) * he2 - 4 * g2 * he1
  rw [hA, hB, show (M - U₁) * (M - U₂) = M ^ 2 - M * (U₁ + U₂) + U₁ * U₂ by ring, hUs, hUp]; dsimp only [D, M, g1, g2, h1, h2]; ring

lemma qfun_para [DecidableEq F] (W : Affine F) [W.IsElliptic] [Fact (QFact W)] [DecidableEq (QFun W)]
    (P : (WL W).Point) (hσP : Point.map (σQ W) P = -P) :
    pdeg W (P + Ipt W) + pdeg W (P - Ipt W) = 2 * pdeg W P + 2 := by
  let E := WL W; let ι := ιQ W; let x := ι RatFunc.X
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change pdeg W (0 + Ipt W) + pdeg W (0 - Ipt W) = 2 * pdeg W 0 + 2; rw [zero_add, zero_sub, pdeg_neg, pdeg_I]; rfl
  have hfx {Q : E.Point} {z y h} (hQ : Q = .some z y h) (hσ : Point.map (σQ W) Q = -Q) : z = ι z.re :=
    qfun_σ_fix W z (by rw [hQ, Point.map_some, Point.neg_some] at hσ; exact (Point.some.inj hσ).1)
  have hx1 := hfx rfl hσP; set u := x₁.re
  by_cases hu : u = RatFunc.X
  · have hxeq : x₁ = x := by rw [hx1, hu]
    have hq : (y₁ - omega) * (y₁ - E.negY x omega) = 0 := by
      have he1 := (E.equation_iff x₁ y₁).mp h₁.1; have he2 := (E.equation_iff x omega).mp (qfun_I_ns W).1
      rw [hxeq] at he1; dsimp only [negY]; linear_combination he1 - he2
    rcases mul_eq_zero.mp hq with hy | hy
    · have hPI : Point.some x₁ y₁ h₁ = Ipt W := by have := sub_eq_zero.mp hy; subst this; dsimp only [Ipt]; congr 1
      rw [hPI, sub_self, pdeg_2I, pdeg_I]; rfl
    · have hPI : Point.some x₁ y₁ h₁ = -Ipt W := by have := sub_eq_zero.mp hy; dsimp only [Ipt]; rw [Point.neg_some]; congr 1
      rw [hPI, neg_add_cancel, sub_eq_add_neg, show -Ipt W + -Ipt W = -(Ipt W + Ipt W) by abel, pdeg_neg, pdeg_neg, pdeg_2I, pdeg_I]; rfl
  · have hneX : x₁ ≠ x := fun h0 ↦ hu (ι.injective (by rwa [← hx1]))
    obtain ⟨y₃, h₃, hPa⟩ : ∃ y₃ h₃, Point.some x₁ y₁ h₁ + Ipt W = .some (E.addX x₁ x (E.slope x₁ x y₁ omega)) y₃ h₃ := ⟨_, _, Point.add_some (fun h' ↦ hneX h'.1)⟩
    obtain ⟨y₄, h₄, hPs⟩ : ∃ y₄ h₄, Point.some x₁ y₁ h₁ - Ipt W = .some (E.addX x₁ x (E.slope x₁ x y₁ (E.negY x omega))) y₄ h₄ :=
      ⟨_, _, by rw [sub_eq_add_neg]; dsimp only [Ipt]; rw [Point.neg_some]; exact Point.add_some (fun h' ↦ hneX h'.1)⟩
    set x₃L := E.addX x₁ x (E.slope x₁ x y₁ omega); set x₄L := E.addX x₁ x (E.slope x₁ x y₁ (E.negY x omega))
    have hx3 := hfx hPa (by rw [map_add, hσP, σQ_Ipt]; abel); have hx4 := hfx hPs (by rw [map_sub, hσP, σQ_Ipt]; abel)
    set x₃ := x₃L.re; set x₄ := x₄L.re
    obtain ⟨hsumL, hprodL⟩ := qfun_sum_prod E h₁.1 (qfun_I_ns W).1 hneX; obtain ⟨hb2, hb4, hb6, hb8⟩ := wl_b W
    have hsum : (u - RatFunc.X) ^ 2 * (x₃ + x₄) = 2 * u * RatFunc.X * (u + RatFunc.X) + rf (C W.b₂) * u * RatFunc.X + rf (C W.b₄) * (u + RatFunc.X) + rf (C W.b₆) :=
      ι.injective <| by simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; rw [← hx1, ← hx3, ← hx4]; rw [hb2, hb4, hb6] at hsumL; exact hsumL
    have hprod : (u - RatFunc.X) ^ 2 * (x₃ * x₄) = u ^ 2 * RatFunc.X ^ 2 - rf (C W.b₄) * u * RatFunc.X - rf (C W.b₆) * (u + RatFunc.X) - rf (C W.b₈) :=
      ι.injective <| by simp only [map_add, map_sub, map_mul, map_pow]; rw [← hx1, ← hx3, ← hx4]; rw [hb4, hb6, hb8] at hprodL; exact hprodL
    let a := u.num; let b := u.denom; have hb : b ≠ 0 := denom_ne_zero u
    let a₃ := x₃.num; let b₃ := x₃.denom; let a₄ := x₄.num; let b₄ := x₄.denom
    have hb₃ : b₃ ≠ 0 := denom_ne_zero x₃; have hb₄ : b₄ ≠ 0 := denom_ne_zero x₄
    have hrfb : rf b ≠ 0 := algebraMap_ne_zero hb; have hrfb₃ : rf b₃ ≠ 0 := algebraMap_ne_zero hb₃; have hrfb₄ : rf b₄ ≠ 0 := algebraMap_ne_zero hb₄
    let D := (a - X * b) ^ 2; let S := dstS W a b; let T := dstT W a b
    have hu_eq : u = rf a / rf b := (num_div_denom u).symm
    have h3 : x₃ = rf a₃ / rf b₃ := (num_div_denom x₃).symm; have h4 : x₄ = rf a₄ / rf b₄ := (num_div_denom x₄).symm
    have hD0 : D ≠ 0 := pow_ne_zero 2 fun h0 ↦ hu <| by
      rw [hu_eq, div_eq_iff hrfb]; have := congrArg rf h0; rw [map_sub, map_mul, algebraMap_X, map_zero] at this; linear_combination this
    have hDr : rf D = rf b ^ 2 * (u - RatFunc.X) ^ 2 := by dsimp only [D]; rw [map_pow, map_sub, map_mul, algebraMap_X, hu_eq]; field_simp [hrfb]
    have hSr : rf S = rf b ^ 2 * ((u - RatFunc.X) ^ 2 * (x₃ + x₄)) := by rw [hsum, hu_eq]; simp [S, dstS, algebraMap_X, map_ofNat]; field_simp [hrfb]
    have hTr : rf T = rf b ^ 2 * ((u - RatFunc.X) ^ 2 * (x₃ * x₄)) := by rw [hprod, hu_eq]; simp [T, dstT, algebraMap_X]; field_simp [hrfb]
    have hSe : D * (a₃ * b₄ + a₄ * b₃) = S * (b₃ * b₄) := algebraMap_injective F <| by change rf _ = rf _; simp [hDr, hSr, h3, h4]; field_simp [hrfb₃, hrfb₄]
    have hTe : D * (a₃ * a₄) = T * (b₃ * b₄) := algebraMap_injective F <| by change rf _ = rf _; simp [hDr, hTr, h3, h4]; field_simp [hrfb₃, hrfb₄]
    obtain ⟨v, hv⟩ := associated_of_dvd_dvd
      (cop_dvd_of_mul (mul_ne_zero hb₃ hb₄) (cop3 a₃ b₃ a₄ b₄ (isCoprime_num_denom x₃) (isCoprime_num_denom x₄)) hSe hTe)
      (cop_dvd_of_mul hD0 (dst_cop_gen W a b (isCoprime_num_denom u)) (by rw [mul_comm, ← hSe, mul_comm]) (by rw [mul_comm, ← hTe, mul_comm]))
    have hv0 := natDegree_eq_zero_of_isUnit v.isUnit
    have hnd {p₁ p₂ : F[X]} (heq : p₁ * (v : F[X]) = p₂) : p₁.natDegree = p₂.natDegree := by by_cases h0 : p₁ = 0 <;> simp [← heq, h0, natDegree_mul, v.ne_zero, hv0]
    have hm {p q : F[X]} (h : D * p = q * (b₃ * b₄)) : p * (v : F[X]) = q := mul_left_cancel₀ (mul_ne_zero hb₃ hb₄) (by linear_combination p * hv + h)
    rw [hPa, hPs]; dsimp only [pdeg]; rw [← deg_mul3 a₃ b₃ a₄ b₄ hb₃ hb₄, hnd hv, hnd (hm hSe), hnd (hm hTe), dst_deg_gen W a b hb]

lemma powRec_deg (W : Affine F) :
    ∀ k : ℕ, 1 ≤ k → 2 * (powRec (gp W) (hp W) k).1.natDegree ≤ 3 * k ∧ 2 * (powRec (gp W) (hp W) k).2.natDegree + 3 ≤ 3 * k := by
  intro k hk; induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp [powRec]
    · set ab := powRec (gp W) (hp W) (k + 1)
      obtain ⟨hA, hB⟩ := ih (by omega); have := gp_deg W; have := hp_deg W
      have : (gp W * ab.2).natDegree ≤ (gp W).natDegree + ab.2.natDegree := natDegree_mul_le
      have : (hp W * ab.2).natDegree ≤ (hp W).natDegree + ab.2.natDegree := natDegree_mul_le
      have : (ab.1 - hp W * ab.2).natDegree ≤ max ab.1.natDegree (hp W * ab.2).natDegree := natDegree_sub_le _ _
      exact ⟨by change 2 * (gp W * ab.2).natDegree ≤ _; omega, by change 2 * (ab.1 - hp W * ab.2).natDegree + 3 ≤ _; omega⟩

noncomputable def frobU (W : Affine F) (q : ℕ) : F[X] :=
  (gp W).comp (X ^ q) + gp W + (powRec (gp W) (hp W) q).1 * hp W +
    2 * (powRec (gp W) (hp W) q).2 * gp W + hp W * (hp W).comp (X ^ q) - (C W.a₂ + X ^ q + X) * (X ^ q - X) ^ 2

noncomputable def frobAlg [Fintype F] (W : Affine F) (p : ℕ) [CharP F p] (r : ℕ+) (hp : p.Prime)
    (hq : Fintype.card F = p ^ (r : ℕ)) : QFun W →ₐ[F] QFun W where
  toFun z := z ^ Fintype.card F
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow Fintype.card_pos.ne'
  map_add' x y := by
    have : CharP (QFun W) p := charP_of_injective_algebraMap (algebraMap F (QFun W)).injective p
    have : ExpChar (QFun W) p := ExpChar.prime hp
    rw [hq]; exact (iterateFrobenius (QFun W) p (r : ℕ)).map_add x y
  commutes' c := by rw [← map_pow, pow_card]

noncomputable def yFib [Fintype F] [DecidableEq F] (W : Affine F) (x₀ : F) : Finset F :=
  univ.filter fun y ↦ y ^ 2 + (hp W).eval x₀ * y = (gp W).eval x₀

lemma frob_sub_x [Fintype F] [DecidableEq F] (W : Affine F) [W.IsElliptic] [Fact (QFact W)]
    [DecidableEq (QFun W)] (p : ℕ) [CharP F p] (r : ℕ+) (hpPrime : p.Prime) (hqpr : Fintype.card F = p ^ (r : ℕ)) :
    let q := Fintype.card F; let A := (powRec (gp W) (hp W) q).1; let B := (powRec (gp W) (hp W) q).2
    ∃ yM hM, Point.map (frobAlg W p r hpPrime hqpr) (Ipt W) + (-1 : ℤ) • Ipt W =
        .some (ιQ W (rf (frobU W q) / rf ((X ^ q - X) ^ 2))) yM hM ∧
      frobU W q = (A + hp W) ^ 2 + gp W * (B + 1) ^ 2 + C W.a₁ * (X ^ q - X) * (A + hp W) - (C W.a₂ + X ^ q + X) * (X ^ q - X) ^ 2 := by
  intro q A B; let g := gp W; let h := hp W; let gq := g.comp (X ^ q); let hq := h.comp (X ^ q)
  let E := WL W; let x : QFun W := ιQ W RatFunc.X; let xq : QFun W := x ^ q
  let Frob := frobAlg W p r hpPrime hqpr; let U := frobU W q; let V : F[X] := (X ^ q - X) ^ 2
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hV_ne : V ≠ 0 := pow_ne_zero 2 fun h0 ↦ by have := congrArg natDegree (sub_eq_zero.mp h0); simp at this; omega
  have hXq_ne : xq ≠ x := fun h0 ↦ by
    have := congrArg natDegree (algebraMap_injective F (by rw [map_pow, algebraMap_X]; exact (ιQ W).injective (by rwa [map_pow]) : rf (X ^ q) = rf X))
    simp at this; omega
  obtain ⟨hΦ, hΦx⟩ : ∃ hΦ, Point.map Frob (Ipt W) = .some xq (omega ^ q) hΦ :=
    ⟨by change E.Nonsingular (Frob x) (Frob omega); exact (W.baseChange_nonsingular Frob.injective _ _).mpr (qfun_I_ns W),
      by dsimp only [Ipt]; rw [Point.map_some]; rfl⟩
  obtain ⟨yM, hM, hΦmI⟩ : ∃ yM hM, Point.map Frob (Ipt W) + (-1 : ℤ) • Ipt W =
      .some (E.addX xq x (E.slope xq x (omega ^ q) (E.negY x omega))) yM hM :=
    ⟨_, _, by rw [neg_one_zsmul, hΦx]; dsimp only [Ipt]; rw [Point.neg_some]; exact Point.add_some (fun h' ↦ hXq_ne h'.1)⟩
  set xM := E.addX xq x (E.slope xq x (omega ^ q) (E.negY x omega))
  have hfix : xM = ιQ W xM.re := qfun_σ_fix W xM (by
    have hσΦ : Point.map (σQ W) (Point.map Frob (Ipt W)) = -Point.map Frob (Ipt W) := by
      rw [Point.map_map, show (σQ W).comp Frob = Frob.comp (σQ W) from AlgHom.ext fun z ↦ star_pow z q, ← Point.map_map, σQ_Ipt, map_neg]
    have hσ1 : Point.map (σQ W) (Point.map Frob (Ipt W) + (-1 : ℤ) • Ipt W) = -(Point.map Frob (Ipt W) + (-1 : ℤ) • Ipt W) := by
      rw [map_add, map_zsmul, hσΦ, σQ_Ipt, smul_neg, neg_add]
    rw [hΦmI, Point.map_some, Point.neg_some] at hσ1; exact (Point.some.inj hσ1).1)
  have hhq : ιP W hq = E.a₁ * xq + E.a₃ := by simp only [hq, h, hp, add_comp, mul_comp, C_comp, X_comp, map_add, map_mul, map_pow, ιP_X]; rfl
  have hgq : ιP W gq = xq ^ 3 + E.a₂ * xq ^ 2 + E.a₄ * xq + E.a₆ := by simp only [gq, g, gp, add_comp, mul_comp, pow_comp, C_comp, X_comp, map_add, map_mul, map_pow, ιP_X]; rfl
  have hωq_sq : ((omega : QFun W) ^ q) ^ 2 + ιP W hq * omega ^ q = ιP W gq := by
    have hF := congrArg Frob (qfun_ω_sq W); have hFc (c : F) := Frob.commutes c
    have hFh : Frob (ιP W h) = ιP W hq := by rw [qfun_hh_eq, map_add, map_mul, hhq]; change Frob (algebraMap F (QFun W) W.a₁) * xq + Frob (algebraMap F (QFun W) W.a₃) = _; rw [hFc, hFc]; rfl
    have hFg : Frob (ιP W g) = ιP W gq := by
      rw [qfun_hg_eq, map_add, map_add, map_add, map_mul, map_mul, map_pow, map_pow, hgq]
      change xq ^ 3 + Frob (algebraMap F (QFun W) W.a₂) * xq ^ 2 + Frob (algebraMap F (QFun W) W.a₄) * xq + Frob (algebraMap F (QFun W) W.a₆) = _; rw [hFc, hFc, hFc]; rfl
    rw [map_add, map_pow, map_mul, hFh, hFg] at hF; exact hF
  have hLHS : ιP W V * xM = (omega ^ q - (-omega - ιP W h)) ^ 2 + E.a₁ * (omega ^ q - (-omega - ιP W h)) * (xq - x) - (E.a₂ + xq + x) * (xq - x) ^ 2 := by
    have hVL : ιP W V = (xq - x) ^ 2 := by simp only [V, map_pow, map_sub, ιP_X]; rfl
    have hbar : E.negY x omega = -omega - ιP W h := by dsimp only [negY]; linear_combination qfun_hh_eq W
    dsimp only [xM, addX]; rw [Affine.slope_of_X_ne hXq_ne, hbar, hVL]; field_simp [sub_ne_zero.mpr hXq_ne]; ring
  have hre_LHS : (ιP W V * xM).re = rf V * xM.re := by
    have := congrArg (fun z ↦ (ιQ W (rf V) * z).re) hfix; rw [← map_mul, qfun_re_ι] at this; exact this
  have hωq := powRec_ring (ιP W) g h omega (qfun_ω_sq W) q
  have hre_U : rf V * xM.re = rf U := by
    have hUL : ιP W U = ιP W gq + ιP W g + ιP W A * ιP W h + 2 * ιP W B * ιP W g + ιP W h * ιP W hq - (E.a₂ + xq + x) * (xq - x) ^ 2 := by
      simp only [U, frobU, gq, hq, g, h, map_sub, map_add, map_mul, map_pow, map_ofNat, ιP_X]; rfl
    have hprod : (omega : QFun W) ^ q * (2 * omega + ιP W h) - (ιP W A * ιP W h + 2 * ιP W B * ιP W g) = (2 * ιP W A - ιP W B * ιP W h) * omega := by
      rw [hωq]; linear_combination 2 * ιP W B * qfun_ω_sq W
    have ha1d : E.a₁ * (xq - x) = ιP W hq - ιP W h := by linear_combination -hhq + qfun_hh_eq W
    have hUe : ιP W V * xM = ιP W U + ιP W (2 * A - B * h + hq) * omega := by
      rw [hLHS, hUL]; simp only [map_add, map_sub, map_mul, map_ofNat]
      linear_combination hωq_sq + qfun_ω_sq W + hprod + (omega ^ q + omega + ιP W h) * ha1d
    rw [← hre_LHS, hUe, qfun_re_lin]
  let U' := (A + h) ^ 2 + g * (B + 1) ^ 2 + C W.a₁ * (X ^ q - X) * (A + h) - (C W.a₂ + X ^ q + X) * (X ^ q - X) ^ 2
  have hre_sq : rf V * xM.re = rf U' := by
    have hd : (omega : QFun W) ^ q - (-omega - ιP W h) = ιP W (A + h) + ιP W (B + 1) * omega := by rw [hωq]; simp only [map_add, map_one]; ring
    have hsq : (ιP W (A + h) + ιP W (B + 1) * omega) ^ 2 = ιP W ((A + h) ^ 2 + g * (B + 1) ^ 2) + ιP W (2 * (A + h) * (B + 1) - h * (B + 1) ^ 2) * omega := by
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]; linear_combination (ιP W B + 1) ^ 2 * qfun_ω_sq W
    have hsp : ιP W V * xM = ιP W U' + ιP W (2 * (A + h) * (B + 1) - h * (B + 1) ^ 2 + C W.a₁ * (X ^ q - X) * (B + 1)) * omega := by
      rw [hLHS, hd, hsq, show E.a₁ = ιP W (C W.a₁) from rfl, show E.a₂ = ιP W (C W.a₂) from rfl]
      dsimp only [U']; simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, ιP_X]; dsimp only [x, xq]; ring
    rw [← hre_LHS, hsp, qfun_re_lin]
  have hxM_eq : xM = ιQ W (rf U / rf V) := by rw [hfix]; congr 1; exact (eq_div_iff (algebraMap_ne_zero hV_ne)).mpr (by rw [mul_comm, hre_U])
  rw [hxM_eq] at hM; exact ⟨yM, hM, by rw [hΦmI]; congr 1, algebraMap_injective F (hre_U.symm.trans hre_sq)⟩

lemma frob_sub_ord [Fintype F] [DecidableEq F] (W : Affine F) [W.IsElliptic] [Fact (QFact W)]
    (p : ℕ) [CharP F p] (r : ℕ+) (hpPrime : p.Prime) (hqpr : Fintype.card F = p ^ (r : ℕ)) (hq3 : 3 ≤ Fintype.card F)
    (U : F[X]) :
    let q := Fintype.card F; let A := (powRec (gp W) (hp W) q).1; let B := (powRec (gp W) (hp W) q).2
    U = (A + hp W) ^ 2 + gp W * (B + 1) ^ 2 + C W.a₁ * (X ^ q - X) * (A + hp W) - (C W.a₂ + X ^ q + X) * (X ^ q - X) ^ 2 →
    ∀ x₀ : F, let cnt := (yFib W x₀).card
      cnt ≤ 2 ∧ ((X - C x₀) ^ (2 - cnt) ∣ U) ∧ (cnt ≠ 0 → ¬ (X - C x₀) ^ (3 - cnt) ∣ U) := by
  intro q A B hUsq x₀ cnt; let g := gp W; let h := hp W; let g₀ := g.eval x₀; let h₀ := h.eval x₀; let d₀ : F[X] := X - C x₀
  have hUev : U.eval x₀ = (A.eval x₀ + h₀) ^ 2 + g₀ * (B.eval x₀ + 1) ^ 2 := by rw [hUsq]; simp [q, pow_card]; rfl
  let P₀ : F[X] := X ^ 2 + C h₀ * X - C g₀
  have hP0_ne : P₀ ≠ 0 := fun h0 ↦ by have := congrArg (·.coeff 2) h0; simp [P₀] at this
  have hP0_deg : P₀.natDegree ≤ 2 := by dsimp only [P₀]; compute_degree!
  have hcnt_le : cnt ≤ 2 :=
    (Multiset.card_le_card ((Multiset.le_iff_subset (yFib W x₀).nodup).mpr fun y hy ↦ by
      rw [mem_roots hP0_ne, IsRoot.def]; simp [P₀]; linear_combination (mem_filter.mp hy).2)).trans ((Polynomial.card_roots' P₀).trans hP0_deg)
  rcases (by omega : cnt = 0 ∨ cnt = 1 ∨ cnt = 2) with hc0 | hc1 | hc2
  · refine ⟨by omega, ?_, fun h ↦ absurd hc0 h⟩
    rw [hc0]; simp only [Nat.sub_zero]
    have : Fact (∀ y : F, y ^ 2 ≠ g₀ + (-h₀) * y) := ⟨fun y hy ↦ by
      have : 0 < cnt := card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, by linear_combination hy⟩⟩; omega⟩
    let K₂ := QuadraticAlgebra F g₀ (-h₀); let ω₂ : K₂ := omega; let ι₂ := algebraMap F K₂
    have hω2_sq : ω₂ ^ 2 + ι₂ h₀ * ω₂ = ι₂ g₀ := by rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_neg]; ring
    have : CharP K₂ p := charP_of_injective_algebraMap ι₂.injective p; have : ExpChar K₂ p := ExpChar.prime hpPrime
    have hω2q_root : (ω₂ ^ q - ω₂) * (ω₂ ^ q - star ω₂) = 0 := by
      have hF := congrArg (· ^ q) hω2_sq
      rw [show (ω₂ ^ 2 + ι₂ h₀ * ω₂) ^ q = (ω₂ ^ 2) ^ q + (ι₂ h₀ * ω₂) ^ q by dsimp only [q]; rw [hqpr]; exact (iterateFrobenius K₂ p (r : ℕ)).map_add _ _,
        mul_pow, ← map_pow, ← map_pow, pow_card, pow_card, ← pow_mul, mul_comm 2 q, pow_mul] at hF
      have hs : ω₂ + star ω₂ = -ι₂ h₀ := by ext <;> simp [K₂, ω₂, ι₂]
      have hp : ω₂ * star ω₂ = -ι₂ g₀ := by ext <;> simp [K₂, ω₂, ι₂]
      linear_combination hF - ω₂ ^ q * hs + hp
    have hω2q_ne : ω₂ ^ q ≠ ω₂ := fun heq ↦ by
      have hprod : (X ^ q - X : K₂[X]) = ∏ c : F, (X - C (ι₂ c)) := by
        simpa [q, Polynomial.map_prod] using congrArg (Polynomial.map ι₂) (X_pow_card_sub_X_prod (F := F))
      have hev := congrArg (eval ω₂) hprod; rw [eval_sub, eval_pow, eval_X, heq, sub_self, eval_prod] at hev
      obtain ⟨c, _, hc⟩ := prod_eq_zero_iff.mp hev.symm
      have := congrArg im (sub_eq_zero.mp (by simpa using hc)); simp [K₂, ω₂, ι₂] at this
    have hABq := powRec_ring (ι₂.comp (evalRingHom x₀)) g h ω₂ hω2_sq q
    rw [sub_eq_zero.mp ((mul_eq_zero.mp hω2q_root).resolve_left (sub_ne_zero.mpr hω2q_ne))] at hABq
    have hdA : d₀ ∣ A + h := dvd_iff_isRoot.mpr (by have h1 := congrArg re hABq; simp [K₂, ω₂, ι₂] at h1; simp [IsRoot.def, A, g, h, ← h1, h₀])
    have hdB : d₀ ∣ B + 1 := dvd_iff_isRoot.mpr (by have h1 := congrArg im hABq; simp [K₂, ω₂, ι₂] at h1; simp [IsRoot.def, B, g, h, ← h1])
    have hdX : d₀ ∣ X ^ q - X := dvd_iff_isRoot.mpr (by simp [q, pow_card])
    rw [hUsq]
    exact dvd_sub (dvd_add (dvd_add (pow_dvd_pow_of_dvd hdA 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdB 2) _))
      (by rw [mul_assoc, sq]; exact dvd_mul_of_dvd_right (mul_dvd_mul hdX hdA) _)) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdX 2) _)
  · obtain ⟨y₀, hy₀⟩ := card_eq_one.mp hc1
    have hy₀_root : y₀ ^ 2 + h₀ * y₀ = g₀ := (mem_filter.mp (show y₀ ∈ yFib W x₀ from hy₀.symm ▸ mem_singleton_self y₀)).2
    have hdbl : 2 * y₀ + h₀ = 0 := by
      have hm : -y₀ - h₀ ∈ ({y₀} : Finset F) := by rw [← hy₀]; exact mem_filter.mpr ⟨mem_univ _, by linear_combination hy₀_root⟩
      linear_combination -(mem_singleton.mp hm)
    let α : F[X] := g - C (y₀ ^ 2) - h * C y₀; let β : F[X] := C (2 * y₀) + h
    have hdα : d₀ ∣ α := dvd_iff_isRoot.mpr (by simp [α]; linear_combination -hy₀_root)
    have hdβ : d₀ ∣ β := dvd_iff_isRoot.mpr (by simp [β]; exact hdbl)
    let Er k := (powRec α β k).1; let Ei k := (powRec α β k).2; let η : QFun W := omega - ιP W (C y₀)
    have hη_sq : η ^ 2 + ιP W β * η = ιP W α := by dsimp only [η, α, β]; simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]; linear_combination qfun_ω_sq W
    have hE_dvd : ∀ k, 2 ≤ k → (d₀ ∣ Er k) ∧ (d₀ ∣ Ei k) := by
      intro k hk; induction k with
      | zero => omega
      | succ k ih =>
        rcases k with _ | _ | k
        · omega
        · exact ⟨by simpa [Er, Ei, powRec] using hdα, by simpa [Er, Ei, powRec] using dvd_neg.mpr hdβ⟩
        · obtain ⟨hr, hi⟩ := ih (by omega); exact ⟨dvd_mul_of_dvd_left hdα _, dvd_sub hr (dvd_mul_of_dvd_left hdβ _)⟩
    have hEr2 : d₀ ^ 2 ∣ Er q := by
      obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
      rw [hk]; change d₀ ^ 2 ∣ α * Ei k; rw [sq]; exact mul_dvd_mul hdα (hE_dvd k (by omega)).2
    have hAB_E : A + C y₀ * B = C y₀ + Er q ∧ B = Ei q := by
      have : CharP (QFun W) p := charP_of_injective_algebraMap (algebraMap F (QFun W)).injective p
      have : ExpChar (QFun W) p := ExpChar.prime hpPrime
      have hωq_η : (omega : QFun W) ^ q = ιP W (C y₀ + Er q - C y₀ * Ei q) + ιP W (Ei q) * omega := by
        rw [show (omega : QFun W) ^ q = (ιP W (C y₀) + η) ^ q by simp [η],
          show (ιP W (C y₀) + η) ^ q = ιP W (C y₀) ^ q + η ^ q by dsimp only [q]; rw [hqpr]; exact (iterateFrobenius (QFun W) p (r : ℕ)).map_add _ _,
          show ιP W (C y₀) ^ q = ιP W (C y₀) by rw [← map_pow, ← map_pow, pow_card], powRec_ring (ιP W) α β η hη_sq q]
        simp [η, Er, Ei]; ring
      have h1 := (powRec_ring (ιP W) g h omega (qfun_ω_sq W) q).symm.trans hωq_η
      have hB : B = Ei q := algebraMap_injective F (by have := congrArg im h1; rwa [qfun_im_lin, qfun_im_lin] at this)
      have hA : A = C y₀ + Er q - C y₀ * Ei q := algebraMap_injective F (by have := congrArg re h1; rwa [qfun_re_lin, qfun_re_lin] at this)
      exact ⟨by rw [hA, hB]; ring, hB⟩
    have hBq0 : B.eval x₀ = 0 := by rw [hAB_E.2]; exact dvd_iff_isRoot.mp (hE_dvd q (by omega)).2
    have hAq0 : A.eval x₀ = y₀ := by
      have hEr0 : (Er q).eval x₀ = 0 := dvd_iff_isRoot.mp (hE_dvd q (by omega)).1
      have := congrArg (eval x₀) hAB_E.1; simp [hBq0, hEr0] at this; exact this
    refine ⟨by omega, ?_, ?_⟩
    · simp only [hc1, Nat.reduceSub, pow_one, dvd_iff_isRoot, IsRoot.def]
      rw [hUev, hAq0, hBq0]; linear_combination -hy₀_root + (y₀ + h₀) * hdbl
    · intro _ hU2; simp only [hc1, Nat.reduceSub] at hU2
      have hder0 {P : F[X]} (hd : d₀ ^ 2 ∣ P) : (derivative P).eval x₀ = 0 := by obtain ⟨Q, rfl⟩ := hd; simp [d₀, derivative_pow]
      have hABd0 : (derivative A).eval x₀ + y₀ * (derivative B).eval x₀ = 0 := by
        have := congrArg (fun f ↦ (derivative f).eval x₀) hAB_E.1; simp [hder0 hEr2] at this; exact this
      have hXq_der : derivative (X ^ q : F[X]) = 0 := by
        rw [derivative_X_pow, show (q : F) = 0 by dsimp only [q]; rw [hqpr, Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow r.ne_zero], map_zero, zero_mul]
      have hU_der : (derivative U).eval x₀ = (derivative g).eval x₀ - W.a₁ * y₀ := by
        rw [hUsq]
        simp [hXq_der, hAq0, hBq0, q, pow_card, derivative_pow, show (derivative (hp W)).eval x₀ = W.a₁ by simp [hp]]
        dsimp only [g₀, h₀, g, h] at hy₀_root hdbl ⊢
        linear_combination -2 * y₀ * hABd0 + (2 * (derivative A).eval x₀ + W.a₁) * hdbl - 2 * (derivative B).eval x₀ * (hy₀_root - y₀ * hdbl)
      have hns : W.Nonsingular x₀ y₀ := W.equation_iff_nonsingular.mp ((W.equation_iff x₀ y₀).mpr (by
        simp [g₀, h₀, g, h, hp, gp] at hy₀_root; linear_combination hy₀_root))
      refine hns.2.elim (fun hx ↦ hx ?_) (fun hy ↦ hy ?_)
      · rw [W.evalEval_polynomialX]; rw [hder0 hU2] at hU_der
        rw [show (derivative g).eval x₀ = 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ by simp [g, gp]; ring] at hU_der; linear_combination hU_der
      · rw [W.evalEval_polynomialY]; simp [h₀, h, hp] at hdbl; linear_combination hdbl
  · refine ⟨by omega, by rw [hc2]; simp, fun _ ↦ ?_⟩
    simp only [hc2, Nat.reduceSub, pow_one, dvd_iff_isRoot, IsRoot.def]
    obtain ⟨y₁, y₂, hne, hpair⟩ := card_eq_two.mp hc2
    have hy1 : y₁ ^ 2 + h₀ * y₁ = g₀ := (mem_filter.mp (show y₁ ∈ yFib W x₀ from hpair.symm ▸ mem_insert_self y₁ {y₂})).2
    have hy2 : y₂ ^ 2 + h₀ * y₂ = g₀ := (mem_filter.mp (show y₂ ∈ yFib W x₀ from hpair.symm ▸ mem_insert_of_mem (mem_singleton_self y₂))).2
    have hsum12 : y₁ + y₂ = -h₀ := by
      linear_combination (mul_eq_zero.mp (show (y₁ - y₂) * (y₁ + y₂ + h₀) = 0 by linear_combination hy1 - hy2)).resolve_left (sub_ne_zero.mpr hne)
    have hAB1 := powRec_ring (evalRingHom x₀) g h y₁ hy1 q; have hAB2 := powRec_ring (evalRingHom x₀) g h y₂ hy2 q
    simp only [coe_evalRingHom, q, pow_card] at hAB1 hAB2
    have hBq : B.eval x₀ = 1 := by
      linear_combination -(mul_eq_zero.mp (show (y₁ - y₂) * (1 - B.eval x₀) = 0 by dsimp only [B]; linear_combination hAB1 - hAB2)).resolve_left (sub_ne_zero.mpr hne)
    have hAq : A.eval x₀ = 0 := by dsimp only [A, B] at hBq ⊢; rw [hBq, one_mul] at hAB1; linear_combination -hAB1
    rw [hUev, hAq, hBq, show (0 + h₀) ^ 2 + g₀ * (1 + 1) ^ 2 = (y₁ - y₂) ^ 2 by linear_combination -2 * hy1 - 2 * hy2 + (y₁ + y₂ + h₀) * hsum12]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hne)

lemma hasse_finite [Fintype F] [DecidableEq F] (W : Affine F) [W.IsElliptic] :
    |((Fintype.card F : ℤ) + 1 - (Nat.card W.Point : ℤ) : ℝ)| ≤ 2 * √(Fintype.card F : ℝ) := by
  classical
  let q := Fintype.card F; let N := Nat.card W.Point; obtain ⟨p, hpChar⟩ := CharP.exists F; obtain ⟨r, hpPrime, hqpr⟩ := FiniteField.card F p
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hEq_iff (x₀ y : F) : y ^ 2 + (hp W).eval x₀ * y = (gp W).eval x₀ ↔ W.Equation x₀ y := by
    rw [W.equation_iff]; simp [hp, gp]; constructor <;> intro h <;> linear_combination h
  let cnt (x₀ : F) : ℕ := (yFib W x₀).card
  have hN_card : N = 1 + ∑ x₀ : F, cnt x₀ := by
    let e : W.Point ≃ Option ((univ : Finset F).sigma (yFib W)) :=
      { toFun := fun | .zero => none | .some x y h => some ⟨⟨x, y⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, (hEq_iff x y).mpr h.1⟩⟩⟩
        invFun := fun | none => .zero | some ⟨⟨x, y⟩, h⟩ => .some x y (W.equation_iff_nonsingular.mp ((hEq_iff x y).mp (mem_filter.mp (mem_sigma.mp h).2).2))
        left_inv := fun P ↦ by cases P <;> rfl
        right_inv := fun | none => rfl | some ⟨⟨_, _⟩, _⟩ => rfl }
    dsimp only [N]; rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe, card_sigma, add_comm]
  suffices hsq : ((q : ℤ) + 1 - (N : ℤ)) ^ 2 ≤ 4 * (q : ℤ) by
    have : ((q : ℝ) + 1 - N) ^ 2 ≤ (2 * √(q : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]; exact_mod_cast hsq
    push_cast; rw [abs_le]; constructor <;> nlinarith [Real.sqrt_nonneg q]
  by_cases hqeq2 : q = 2
  · have : ∑ x₀ : F, cnt x₀ ≤ 4 := (sum_le_sum fun _ _ ↦ (card_le_univ _).trans (by change Fintype.card F ≤ 2; omega)).trans (by simp [q, hqeq2])
    have : (1 : ℤ) ≤ N := by rw [hN_card]; omega
    have : (N : ℤ) ≤ 5 := by rw [hN_card]; omega
    rw [hqeq2]; norm_num; nlinarith
  have hq3 : 3 ≤ q := by omega
  have : Fact (QFact W) := qfun_field_facts W
  let Frob := frobAlg W p r hpPrime hqpr; let Φ : (WL W).Point := Point.map Frob (Ipt W)
  have hσ_lin (n : ℤ) : Point.map (σQ W) (Φ + n • Ipt W) = -(Φ + n • Ipt W) := by
    have hσΦ : Point.map (σQ W) Φ = -Φ := by dsimp only [Φ]; rw [Point.map_map, show (σQ W).comp Frob = Frob.comp (σQ W) from AlgHom.ext fun z ↦ star_pow z q, ← Point.map_map, σQ_Ipt, map_neg]
    rw [map_add, map_zsmul, hσΦ, σQ_Ipt, smul_neg, neg_add]
  let d : ℤ → ℤ := fun n ↦ (pdeg W (Φ + n • Ipt W) : ℤ)
  have hrec (n : ℤ) : d (n + 1) + d (n - 1) = 2 * d n + 2 := by
    dsimp only [d]
    rw [show Φ + (n + 1) • Ipt W = (Φ + n • Ipt W) + Ipt W by rw [add_zsmul, one_zsmul, add_assoc],
      show Φ + (n - 1) • Ipt W = (Φ + n • Ipt W) - Ipt W by rw [sub_zsmul, one_zsmul, add_sub_assoc, sub_eq_add_neg]]
    exact_mod_cast qfun_para W (Φ + n • Ipt W) (hσ_lin n)
  have hd_quad (n : ℤ) : d n = n ^ 2 + (d 0 - d (-1) + 1) * n + d 0 ∧ d (n + 1) = (n + 1) ^ 2 + (d 0 - d (-1) + 1) * (n + 1) + d 0 := by
    refine Int.induction_on n ⟨by ring, by have := hrec 0; rw [zero_sub] at this; linarith⟩
      (fun k ⟨h1, h2⟩ ↦ ⟨h2, by have := hrec (k + 1); rw [add_sub_cancel_right] at this; linarith⟩)
      (fun k ⟨h1, h2⟩ ↦ ⟨by have := hrec (-k); linarith, by rw [sub_add_cancel]; exact h1⟩)
  have hd0 : d 0 = (q : ℤ) := by
    dsimp only [d]; rw [zero_zsmul, add_zero]; dsimp only [Φ, Ipt]; rw [Point.map_some]; dsimp only [pdeg]
    rw [show Frob (ιQ W RatFunc.X) = ιQ W (RatFunc.X ^ q) by change (ιQ W RatFunc.X) ^ q = _; rw [map_pow],
      qfun_re_ι, show RatFunc.X ^ q = rf (X ^ q) / rf (1 : F[X]) by simp [algebraMap_X], rdeg_cop one_ne_zero isCoprime_one_right]; simp
  let g := gp W; let h := hp W; let A := (powRec g h q).1; let B := (powRec g h q).2; let U := frobU W q; let V : F[X] := (X ^ q - X) ^ 2
  let d₀ (x₀ : F) : F[X] := X - C x₀
  have hV_prod : V = ∏ x₀ : F, d₀ x₀ ^ 2 := by rw [show V = (X ^ q - X) ^ 2 from rfl, show (X ^ q - X : F[X]) = ∏ x₀ : F, d₀ x₀ from X_pow_card_sub_X_prod, prod_pow]
  have hV_ne : V ≠ 0 := hV_prod ▸ prod_ne_zero_iff.mpr fun x₀ _ ↦ pow_ne_zero 2 (X_sub_C_ne_zero x₀)
  obtain ⟨yM, hM, hΦmI, hUsq⟩ := frob_sub_x W p r hpPrime hqpr
  have hU_deg : U.natDegree = 2 * q + 1 := by
    let P₁ : F[X] := X ^ (q + 2) + 2 * C W.a₂ * X ^ (q + 1) + C W.a₄ * X ^ q + C W.a₄ * X + 2 * C W.a₆
    have hU_rw : U = X ^ (2 * q + 1) + (P₁ + A * h + 2 * B * g + h * h.comp (X ^ q)) := by
      have hgp : g.comp (X ^ q) + g - (C W.a₂ + X ^ q + X) * (X ^ q - X) ^ 2 = X ^ (2 * q + 1) + P₁ := by
        dsimp only [P₁, g, gp]; simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp, pow_succ]
        rw [show X ^ (2 * q) = (X ^ q) ^ 2 by rw [← pow_mul, mul_comm]]; ring
      dsimp only [U, frobU, A, B, g, h]; linear_combination hgp
    have hl {a b : F[X]} (ha : a.natDegree < 2 * q + 1) (hb : b.natDegree < 2 * q + 1) : (a + b).natDegree < 2 * q + 1 := (natDegree_add_le _ _).trans_lt (max_lt ha hb)
    obtain ⟨hAd, hBd⟩ := powRec_deg W q (by omega); have := hp_deg W; have := gp_deg W
    have : P₁.natDegree ≤ q + 2 := by dsimp only [P₁]; compute_degree!
    have : (h.comp (X ^ q)).natDegree ≤ q := by dsimp only [h, hp]; simp only [add_comp, mul_comp, C_comp, X_comp]; compute_degree!
    rw [hU_rw, natDegree_add_eq_left_of_natDegree_lt (by
      rw [natDegree_X_pow]
      refine hl (hl (hl (by omega) ((natDegree_mul_le (p := A) (q := h)).trans_lt (by dsimp only [A, g, h]; omega)))
        (by rw [show 2 * B * g = C 2 * (B * g) by rw [map_ofNat]; ring]
            exact ((natDegree_C_mul_le 2 _).trans (natDegree_mul_le (p := B) (q := g))).trans_lt (by dsimp only [B, g, h]; omega)))
        ((natDegree_mul_le (p := h) (q := h.comp (X ^ q))).trans_lt (by dsimp only [h] at *; omega))), natDegree_X_pow]
  let G : F[X] := ∏ x₀ : F, d₀ x₀ ^ (2 - cnt x₀)
  have hord := frob_sub_ord W p r hpPrime hqpr hq3 U hUsq
  obtain ⟨U₀, hU₀⟩ : G ∣ U := prod_dvd_of_coprime (fun x₁ _ x₂ _ hne ↦
    IsCoprime.pow_left (IsCoprime.pow_right ⟨C (x₂ - x₁)⁻¹, -C (x₂ - x₁)⁻¹, by
      rw [show C (x₂ - x₁)⁻¹ * d₀ x₁ + (-C (x₂ - x₁)⁻¹) * d₀ x₂ = C ((x₂ - x₁)⁻¹ * (x₂ - x₁)) by dsimp only [d₀]; simp only [map_mul, map_sub]; ring,
        inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), map_one]⟩)) fun x₀ _ ↦ (hord x₀).2.1
  obtain ⟨V₀, hV₀⟩ : G ∣ V := hV_prod ▸ prod_dvd_prod_of_dvd _ _ fun x₀ _ ↦ pow_dvd_pow _ (by omega)
  have hG_ne : G ≠ 0 := fun h0 ↦ hV_ne (by rw [hV₀, h0, zero_mul])
  have hV0_ne : V₀ ≠ 0 := fun h0 ↦ hV_ne (by rw [hV₀, h0, mul_zero])
  have hUV_cop : IsCoprime U₀ V₀ := by
    refine isCoprime_of_irreducible_dvd (fun ⟨_, h0⟩ ↦ hV0_ne h0) fun π hπ hπU hπV ↦ ?_
    obtain ⟨x₀, _, hπx⟩ := hπ.prime.exists_mem_finset_dvd (hV_prod ▸ hV₀ ▸ dvd_mul_of_dvd_right hπV G)
    have hlinπ : d₀ x₀ ∣ π := by
      obtain ⟨u, hu⟩ := hπ.prime.dvd_of_dvd_pow hπx
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp (((irreducible_X_sub_C x₀).isUnit_or_isUnit hu).resolve_left hπ.not_isUnit)
      exact ⟨v, by rw [hu, mul_assoc, hv, mul_one]⟩
    let G' := ∏ y ∈ univ.erase x₀, d₀ y ^ (2 - cnt y)
    have hG' : G = d₀ x₀ ^ (2 - cnt x₀) * G' := (mul_prod_erase univ _ (mem_univ x₀)).symm
    by_cases hc0 : cnt x₀ = 0
    · have hG'V0 : G' * V₀ = ∏ y ∈ univ.erase x₀, d₀ y ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero x₀))
        (by rw [← mul_assoc, show d₀ x₀ ^ 2 * G' = G by rw [hG', hc0], ← hV₀, hV_prod, ← mul_prod_erase univ (fun y : F ↦ d₀ y ^ 2) (mem_univ x₀)])
      obtain ⟨y, hy, hdy⟩ := (irreducible_X_sub_C x₀).prime.exists_mem_finset_dvd (hG'V0 ▸ dvd_mul_of_dvd_right (hlinπ.trans hπV) G')
      have hroot := dvd_iff_isRoot.mp ((irreducible_X_sub_C x₀).prime.dvd_of_dvd_pow hdy)
      simp [IsRoot.def, d₀] at hroot; exact (mem_erase.mp hy).1 (sub_eq_zero.mp hroot).symm
    · apply (hord x₀).2.2 hc0; change d₀ x₀ ^ (3 - cnt x₀) ∣ U
      rw [show 3 - cnt x₀ = (2 - cnt x₀) + 1 by have := (hord x₀).1; dsimp only [cnt] at this ⊢; omega, pow_succ, hU₀, hG', mul_assoc]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (hlinπ.trans hπU) G')
  have hG_deg : G.natDegree = ∑ x₀ : F, (2 - cnt x₀) := by rw [natDegree_prod _ _ fun x₀ _ ↦ pow_ne_zero _ (X_sub_C_ne_zero x₀)]; simp [d₀, natDegree_pow]
  have hsum_cnt : ∑ x₀ : F, (2 - cnt x₀) + ∑ x₀ : F, cnt x₀ = 2 * q := by rw [← sum_add_distrib, sum_congr rfl fun x₀ _ ↦ Nat.sub_add_cancel (hord x₀).1]; simp [q, mul_comm]
  have hU0_deg : U₀.natDegree = N := by
    have h1 := congrArg natDegree hU₀; rw [hU_deg, natDegree_mul hG_ne (fun h0 ↦ by rw [hU₀, h0, mul_zero, natDegree_zero] at hU_deg; omega), hG_deg] at h1; rw [hN_card]; omega
  have hV0_deg : V₀.natDegree = N - 1 := by
    have hV_deg : V.natDegree = 2 * q := by rw [hV_prod, natDegree_prod _ _ fun x₀ _ ↦ pow_ne_zero 2 (X_sub_C_ne_zero x₀)]; simp [d₀, natDegree_pow, q, mul_comm]
    have h1 := congrArg natDegree hV₀; rw [hV_deg, natDegree_mul hG_ne hV0_ne, hG_deg] at h1; rw [hN_card]; omega
  have hdm1 : d (-1) = (N : ℤ) := by
    dsimp only [d]; rw [show Φ + (-1 : ℤ) • Ipt W = .some (ιQ W (rf U / rf V)) yM hM from hΦmI]; dsimp only [pdeg]
    rw [qfun_re_ι, show rf U / rf V = rf U₀ / rf V₀ by rw [hU₀, hV₀, map_mul, map_mul, mul_div_mul_left _ _ (algebraMap_ne_zero hG_ne)],
      rdeg_cop hV0_ne hUV_cop, hU0_deg, hV0_deg, max_eq_left (Nat.sub_le _ 1)]
  let c : ℤ := (q : ℤ) + 1 - (N : ℤ)
  have hquad (n : ℤ) : 0 ≤ n ^ 2 + c * n + (q : ℤ) := by have := (hd_quad n).1; rw [hd0, hdm1] at this; have : 0 ≤ d n := Nat.cast_nonneg _; linarith
  by_contra hlt; push Not at hlt; change 4 * (q : ℤ) < c ^ 2 at hlt
  rcases Int.even_or_odd c with ⟨k, hk⟩ | ⟨k, hk⟩
  · have := hquad (-k); rw [hk] at this hlt; nlinarith
  · have h1 := hquad (-k); have h2 := hquad (-(k + 1)); rw [hk] at h1 h2 hlt
    have hqab : k.natAbs * (k + 1).natAbs = p ^ (r : ℕ) := by
      have := congrArg Int.natAbs (show k * (k + 1) = q by nlinarith); simpa [q, hqpr, Int.natAbs_mul] using this
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hpPrime).mp ⟨(k + 1).natAbs, hqab.symm⟩
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hpPrime).mp ⟨k.natAbs, by rw [mul_comm, hqab]⟩
    by_cases h0 : i = 0 ∨ j = 0
    · have hq' : q = k.natAbs * (k + 1).natAbs := hqpr.trans hqab.symm
      rcases h0 with rfl | rfl
      · rw [pow_zero] at hi; rw [hi, one_mul] at hq'; omega
      · rw [pow_zero] at hj; rw [hj, mul_one] at hq'; omega
    · push Not at h0
      have hd1 : (p : ℤ) ∣ k := Int.natCast_dvd.mpr (hi ▸ dvd_pow_self p h0.1)
      have hd2 : (p : ℤ) ∣ k + 1 := Int.natCast_dvd.mpr (hj ▸ dvd_pow_self p h0.2)
      exact hpPrime.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hd2 hd1))

end ManinHasseAllChar

section LocalPowerSeriesBound

open PowerSeries

lemma inv_bound (a b : ℤ) (R : ℝ)
    (hroots : ∃ α β : ℂ, α + β = a ∧ α * β = b ∧ ‖α‖ ≤ R ∧ ‖β‖ ≤ R) :
    let P : Polynomial ℤ := 1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2
    let g : PowerSeries ℤ := invOfUnit (P : PowerSeries ℤ) 1
    g.constantCoeff = 1 ∧ ∀ k : ℕ, |(g.coeff k : ℝ)| ≤ ((k : ℝ) + 1) * R ^ k := by
  intro P g; let P' : PowerSeries ℤ := P
  have hP0 : constantCoeff P' = 1 := by simp [P', P]
  have hmul : P' * g = 1 := mul_invOfUnit P' 1 hP0
  obtain ⟨α, β, hs, hp, hα, hβ⟩ := hroots; have hR : 0 ≤ R := (norm_nonneg α).trans hα
  let fC := Int.castRingHom ℂ; let G (c : ℂ) : PowerSeries ℂ := mk (c ^ ·)
  have h1 (c : ℂ) : (1 - C c * X) * G c = 1 := by
    ext k; rcases k with _ | k
    · simp [G, sub_mul]
    · rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_mk, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_one]; simp [pow_succ']
  have hPm : map fC P' = (1 - C α * X) * (1 - C β * X) := by
    rw [show P' = 1 - C a * X + C b * X ^ 2 by
      simp only [P', P, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X],
      map_add, map_sub, map_one, map_mul, map_mul, map_pow, map_C, map_C, map_X]
    change 1 - C (a : ℂ) * X + C (b : ℂ) * X ^ 2 = _; rw [← hs, ← hp, map_add, map_mul]; ring
  have hG : map fC g = G α * G β := by
    rw [← one_mul (map fC g), ← show map fC P' * (G α * G β) = 1 by
        rw [hPm, show (1 - C α * X) * (1 - C β * X) * (G α * G β) = ((1 - C α * X) * G α) * ((1 - C β * X) * G β) by ring, h1, h1, mul_one],
      mul_comm (map fC _), mul_assoc, ← map_mul, hmul, map_one, mul_one]
  refine ⟨by have h := congrArg constantCoeff hmul; rwa [map_mul, hP0, one_mul, map_one] at h, fun k ↦ ?_⟩
  rw [show |(g.coeff k : ℝ)| = ‖(g.coeff k : ℂ)‖ from (Complex.norm_intCast _).symm,
    show (g.coeff k : ℂ) = (map fC g).coeff k by rw [coeff_map]; rfl, hG, coeff_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x hx ↦ ?_).trans (by rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; rfl))
  simp only [G, coeff_mk, norm_mul, norm_pow]; rw [← HasAntidiagonal.mem_antidiagonal.mp hx, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα _) (pow_le_pow_left₀ (norm_nonneg _) hβ _) (by positivity) (by positivity)

lemma hasse_roots (a : ℤ) (q : ℕ) (ha : |(a : ℝ)| ≤ 2 * √(q : ℝ)) :
    ∃ α β : ℂ, α + β = a ∧ α * β = (q : ℤ) ∧ ‖α‖ ≤ √(q : ℝ) ∧ ‖β‖ ≤ √(q : ℝ) := by
  have hD : 0 ≤ 4 * (q : ℝ) - (a : ℝ) ^ 2 := by
    have := sq_le_sq' (by linarith [abs_nonneg (a : ℝ), Real.sqrt_nonneg q]) ha
    rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)] at this; linarith
  let z : ℂ := ⟨(a : ℝ) / 2, √(4 * (q : ℝ) - (a : ℝ) ^ 2) / 2⟩
  have hn : Complex.normSq z = q := by rw [Complex.normSq_mk]; nlinarith [Real.mul_self_sqrt hD]
  have hz : ‖z‖ = √(q : ℝ) := by rw [Complex.norm_def, hn]
  exact ⟨z, starRingEnd ℂ z, by rw [Complex.add_conj]; simp [z]; ring, by rw [Complex.mul_conj, hn]; simp, hz.le, by rw [Complex.norm_conj]; exact hz.le⟩

end LocalPowerSeriesBound

section NumberFieldLFunction

open NumberField IsDedekindDomain HeightOneSpectrum ArithmeticFunction
open IsLocalRing (ResidueField residue residue_surjective residue_eq_zero_iff mem_maximalIdeal)
open WeierstrassCurve (LFunction localEulerFactor localPowerSeries localPolynomial hasGoodReduction_iff_isElliptic_reduction)
open adicCompletionIntegers (isUnit_iff_valued_eq_one)
open Ideal (absNorm absNorm_apply)
open Ideal.Quotient (eq_zero_iff_mem mk mk_surjective)
open Nat (mem_divisorsAntidiagonal)
open Real (rpow_natCast rpow_mul rpow_add sqrt_eq_rpow rpow_le_rpow)
open PowerSeries (coeff_mk)

abbrev Pl (K : Type*) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

lemma res_card {K : Type*} [Field K] [NumberField K] (v : Pl K) :
    Nat.card (ResidueField (v.adicCompletionIntegers K)) = absNorm v.asIdeal := by
  let Kv := v.adicCompletion K; let Ov := v.adicCompletionIntegers K
  let iO := algebraMap (𝓞 K) K; let iK := algebraMap K Kv; let I := v.asIdeal
  have hK (k : K) : Valued.v (iK k) = v.valuation K k := v.valuedAdicCompletion_eq_valuation' k
  let f := (residue Ov).comp (algebraMap (𝓞 K) Ov)
  have hk : RingHom.ker f = I := by
    ext r; simp only [RingHom.mem_ker, f, RingHom.coe_comp, Function.comp_apply, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    rw [isUnit_iff_valued_eq_one, algebraMap_adicCompletionIntegers_apply]
    change Valued.v (iK (iO r)) ≠ 1 ↔ _; rw [hK, valuation_of_algebraMap, ← intValuation_lt_one_iff_mem]
    exact ⟨lt_of_le_of_ne (v.intValuation_le_one r), ne_of_lt⟩
  have hs : Function.Surjective f := fun y ↦ by
    obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨z, hz⟩ := (denseRange_algebraMap K v).exists_mem_open
      (by convert (Valued.isOpen_ball (R := Kv) 1).preimage (continuous_sub_right x.1); ext; simp; rfl :
        IsOpen {u : Kv | Valued.v (u - x.1) < 1}) ⟨x.1, by simp [Kv]⟩
    have hz : Valued.v (iK z - x.1) < 1 := hz
    obtain ⟨a, b, hb, hq⟩ : z ∈ v.valuationSubringAtPrime K := by
      rw [valuationSubringAtPrime_eq_valuationSubring]; change v.valuation K z ≤ 1
      rw [← hK, show iK z = (iK z - x.1) + x.1 by ring]; exact (map_add_le_max Valued.v _ _).trans (max_le hz.le x.2)
    have := v.isMaximal; let _ : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
    obtain ⟨b', hb'⟩ := mk_surjective (mk I b)⁻¹
    refine ⟨a * b', ?_⟩
    change residue _ (algebraMap (𝓞 K) Ov (a * b')) = residue _ x
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_valued_eq_one]
    apply ne_of_lt; change Valued.v (iK (iO (a * b')) - x.1) < 1
    rw [show iK (iO (a * b')) - x.1 = iK (iO (a * b') - z) + (iK z - x.1) by rw [map_sub]; ring]
    refine (map_add_le_max Valued.v _ _).trans_lt (max_lt ?_ hz)
    have hb0 : iO b ≠ 0 := fun h ↦ hb ((FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa [iO] using h)) ▸ I.zero_mem)
    rw [hK, show iO (a * b') - z = iO (a * (b * b' - 1)) / iO b by
        rw [show z = iO a / iO b by simpa [iO, div_eq_mul_inv] using hq, map_mul, map_mul, map_sub, map_mul, map_one]; field_simp [hb0],
      map_div₀, valuation_of_algebraMap, valuation_of_algebraMap, v.intValuation_eq_one_iff.mpr hb, div_one, intValuation_lt_one_iff_mem]
    exact I.mul_mem_left a (by rw [← eq_zero_iff_mem, map_sub, map_mul, map_one, hb', mul_inv_cancel₀ (by rwa [ne_eq, eq_zero_iff_mem]), sub_self])
  rw [← Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv, hk, absNorm_apply, Submodule.cardQuot_apply]

lemma prod_abs_le_mul_rpow {ι : Type*} (S : Finset ι) (α : ℝ)
    (f : ι → ArithmeticFunction ℤ) (g : ι → ArithmeticFunction ℕ)
    (hfg : ∀ i m, |(f i m : ℝ)| ≤ (g i m : ℝ) * (m : ℝ) ^ α) :
    ∀ n, |((∏ i ∈ S, f i) n : ℝ)| ≤ ((∏ i ∈ S, g i) n : ℝ) * (n : ℝ) ^ α := by
  classical
  induction S using Finset.induction_on with
  | empty => intro n; simp only [prod_empty, one_apply]; split_ifs with h <;> simp [h]
  | @insert a T ha ih =>
    intro n; rw [prod_insert ha, prod_insert ha, mul_apply, mul_apply, Int.cast_sum, Nat.cast_sum, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx ↦ ?_)
    rw [Int.cast_mul, Nat.cast_mul, abs_mul, ← (mem_divisorsAntidiagonal.mp hx).1, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    calc |(f a x.1 : ℝ)| * |((∏ i ∈ T, f i) x.2 : ℝ)|
        ≤ ((g a x.1 : ℝ) * (x.1 : ℝ) ^ α) * (((∏ i ∈ T, g i) x.2 : ℝ) * (x.2 : ℝ) ^ α) := mul_le_mul (hfg a x.1) (ih x.2) (abs_nonneg _) (by positivity)
      _ = _ := by ring

lemma absNorm_prime_pow_and_fiber {K : Type*} [Field K] [NumberField K] :
    (∀ v : Pl K, let p := (absNorm v.asIdeal).minFac
      p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal ∧ ∃ f : ℕ, 1 ≤ f ∧ absNorm v.asIdeal = p ^ f) ∧
    (∀ (p : ℕ) (T : Finset (Pl K)), p.Prime →
      (∀ v ∈ T, (absNorm v.asIdeal).minFac = p) → T.card ≤ Module.finrank ℤ (𝓞 K)) := by
  have h1 (v : Pl K) : let p := (absNorm v.asIdeal).minFac
      p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal ∧ ∃ f : ℕ, 1 ≤ f ∧ absNorm v.asIdeal = p ^ f := by
    have := v.isMaximal
    obtain ⟨p₀, f, hf, hmem, hp₀, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    have hne1 : p₀ ^ f ≠ 1 := (one_lt_pow₀ hp₀.one_lt hf.ne').ne'
    have hmf : (absNorm v.asIdeal).minFac = p₀ :=
      hnorm ▸ (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime hne1) hp₀).mp ((Nat.minFac_prime hne1).dvd_of_dvd_pow (Nat.minFac_dvd _))
    simpa [hmf] using ⟨hp₀, hmem, f, hf, hnorm⟩
  refine ⟨h1, fun p T hp hT ↦ ?_⟩
  have hdvd : (∏ v ∈ T, v.asIdeal) ∣ Ideal.span {(p : 𝓞 K)} :=
    prod_dvd_of_coprime (fun v₁ _ v₂ _ hne ↦ Ideal.isCoprime_iff_sup_eq.mpr
      (v₁.isMaximal.coprime_of_ne v₂.isMaximal fun h ↦ hne (HeightOneSpectrum.ext h)))
      fun v hv ↦ by rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hT v hv ▸ (h1 v).2.1
  have hnd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd)
  rw [Ideal.absNorm_span_natCast, map_prod] at hnd
  have hge : p ^ T.card ≤ ∏ v ∈ T, absNorm v.asIdeal := by
    rw [← prod_const]; exact prod_le_prod' fun v hv ↦ by
      obtain ⟨f, hf, hn⟩ := (h1 v).2.2; rw [hn, hT v hv]; exact le_self_pow₀ hp.one_lt.le (by omega)
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (hge.trans (Nat.le_of_dvd (pow_pos hp.pos _) hnd))

lemma bernoulli_prime_bound (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∃ P₀ : ℕ, ∀ p : ℕ, 2 ≤ p → ∀ j : ℕ,
      ((j : ℝ) + 1) ^ (2 * d) ≤ (if p < P₀ then B₀ else 1) * (p : ℝ) ^ ((j : ℝ) * ε) := by
  let a : ℝ := 2 * d; have ha : 0 < a := by positivity
  let δ : ℝ := (2 : ℝ) ^ (ε / a) - 1; have hδ : 0 < δ := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (div_pos hε ha))
  let c : ℝ := min 1 δ; have hc : 0 < c := lt_min zero_lt_one hδ
  refine ⟨c⁻¹ ^ (2 * d), one_le_pow₀ ((one_le_inv₀ hc).mpr (min_le_left _ _)), Nat.ceil ((2 : ℝ) ^ (a / ε)) + 1, fun p hp j ↦ ?_⟩
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  split_ifs with hlt
  · have hstep : c * ((j : ℝ) + 1) ≤ (p : ℝ) ^ ((j : ℝ) * (ε / a)) :=
      (by nlinarith [min_le_left 1 δ, min_le_right 1 δ, Nat.cast_nonneg (α := ℝ) j] : c * ((j : ℝ) + 1) ≤ 1 + j * δ).trans
        ((one_add_mul_le_pow (by linarith) j).trans ((show (1 + δ) ^ j = (2 : ℝ) ^ ((j : ℝ) * (ε / a)) by
          dsimp only [δ]; rw [add_sub_cancel, ← rpow_natCast, ← rpow_mul (by norm_num)]; ring_nf) ▸ rpow_le_rpow (by norm_num) hpR (by positivity)))
    have hpow : (c * ((j : ℝ) + 1)) ^ (2 * d) ≤ (p : ℝ) ^ ((j : ℝ) * ε) :=
      (pow_le_pow_left₀ (by positivity) hstep _).trans_eq (by rw [← rpow_natCast, ← rpow_mul hp0.le]; congr 1; dsimp only [a]; push_cast; field_simp [ha.ne'])
    calc ((j : ℝ) + 1) ^ (2 * d) = c⁻¹ ^ (2 * d) * (c * ((j : ℝ) + 1)) ^ (2 * d) := by rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  · have h2p : (2 : ℝ) ^ (2 * d) ≤ (p : ℝ) ^ ε :=
      (show (2 : ℝ) ^ (2 * d) = ((2 : ℝ) ^ (a / ε)) ^ ε by rw [← rpow_mul (by norm_num), div_mul_cancel₀ _ hε.ne', ← rpow_natCast]; dsimp only [a]; push_cast; rfl).trans_le <|
        rpow_le_rpow (by positivity) ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ (a / ε)) ≤ p))) hε.le
    rw [one_mul]
    calc ((j : ℝ) + 1) ^ (2 * d) ≤ ((2 : ℝ) ^ j) ^ (2 * d) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := j))) _
      _ = ((2 : ℝ) ^ (2 * d)) ^ j := by rw [← pow_mul, mul_comm j, pow_mul]
      _ ≤ ((p : ℝ) ^ ε) ^ j := pow_le_pow_left₀ (by positivity) h2p j
      _ = (p : ℝ) ^ ((j : ℝ) * ε) := by rw [← rpow_natCast, ← rpow_mul hp0.le, mul_comm]

theorem lfunction_le_cpow
    (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 →
      ‖(E.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  classical
  let q (v : Pl K) := absNorm v.asIdeal; let pv (v : Pl K) := (q v).minFac
  let ps (v : Pl K) := (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let ef (v : Pl K) := ofPowerSeries (q v) (ps v); have hni := absNorm_prime_pow_and_fiber (K := K)
  have hq1 (v : Pl K) : 1 < q v := by obtain ⟨hp, _, f, hf, hnf⟩ := hni.1 v; rw [show q v = (pv v) ^ f from hnf]; exact one_lt_pow₀ hp.one_lt (by omega)
  have hps (v : Pl K) : (ps v).constantCoeff = 1 ∧ ∀ k : ℕ, |((ps v).coeff k : ℝ)| ≤ ((k : ℝ) + 1) * (√(q v : ℝ)) ^ k := by
    let Ov := v.adicCompletionIntegers K; let RF := ResidueField Ov; have hc := res_card v
    have h1 : (1 : ℝ) ≤ √(q v : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (hq1 v).le)
    have hb (c : ℤ) (h : |(c : ℝ)| ≤ √(q v : ℝ)) := inv_bound c 0 (√(q v : ℝ)) ⟨c, 0, by simp, by simp, by simpa using h, by simp [Real.sqrt_nonneg]⟩
    dsimp only [ps, localPowerSeries, localPolynomial]; split_ifs with hg hsp hm
    · let W' := (E.baseChange (v.adicCompletion K)).minimal Ov
      have : W'.IsMinimal Ov := hg.toIsMinimal
      have : (W'.reduction Ov).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction (R := Ov) (W := W')).mp hg
      have : Finite RF := Nat.finite_of_card_ne_zero (by rw [hc]; exact (lt_trans zero_lt_one (hq1 v)).ne')
      let _ : Fintype RF := Fintype.ofFinite RF; have hH := hasse_finite (W'.reduction Ov).toAffine
      rw [← Nat.card_eq_fintype_card, hc] at hH; rw [hc]
      exact inv_bound _ (q v : ℤ) (√(q v : ℝ)) (hasse_roots _ (q v) (by exact_mod_cast hH))
    · simpa using hb 1 (by simpa using h1)
    · simpa [sub_neg_eq_add] using hb (-1) (by simpa using h1)
    · simpa using hb 0 (by simp [Real.sqrt_nonneg])
  have : Northcott q := ⟨fun B ↦ (Ideal.finite_setOfPred_absNorm_le B).preimage fun _ _ _ _ h ↦ HeightOneSpectrum.ext h⟩
  let d := Module.finrank ℤ (𝓞 K)
  obtain ⟨B₀, hB0, P₀, hbern⟩ := bernoulli_prime_bound d (Nat.succ_le_of_lt Module.finrank_pos) ε hε
  refine ⟨B₀ ^ P₀, fun n hn ↦ ?_⟩
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (tendsTo_eulerProduct_ofPowerSeries q ps (fun v ↦ (hps v).1) n)
  let N (v : Pl K) : ArithmeticFunction ℕ := ofPowerSeries (q v) (PowerSeries.mk (· + 1))
  have hNb (v : Pl K) (m : ℕ) : |(ef v m : ℝ)| ≤ (N v m : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp only [ef, N]; rw [ofPowerSeries_apply (hq1 v), ofPowerSeries_apply (hq1 v)]
    by_cases hm : ∃ k, (q v) ^ k = m
    · obtain ⟨k, rfl⟩ := hm
      rw [(Nat.pow_right_injective (hq1 v)).extend_apply, (Nat.pow_right_injective (hq1 v)).extend_apply, coeff_mk,
        Nat.cast_pow, ← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _), mul_comm (k : ℝ), rpow_mul (Nat.cast_nonneg _), rpow_natCast, ← sqrt_eq_rpow]
      push_cast; exact (hps v).2 k
    · simp [Function.extend_apply' _ _ _ hm]
  let P := S.image pv; let fc (T : Finset (Pl K)) p := (T.filter fun v ↦ pv v = p).card
  have hPp : ∀ p ∈ P, p.Prime := fun p hp ↦ by obtain ⟨v, _, rfl⟩ := mem_image.mp hp; exact (hni.1 v).1
  have hNbound : ∀ T ⊆ S, ∀ m ≠ 0, (∏ v ∈ T, N v) m ≤ ∏ p ∈ P, (m.factorization p + 1) ^ (2 * fc T p) := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _ m _; simp only [prod_empty, one_apply, fc, filter_empty, card_empty, mul_zero, pow_zero, prod_const_one]; split_ifs <;> omega
    | @insert v₀ T hv₀ ih =>
      intro hsub m hm0; rw [prod_insert hv₀, mul_apply]
      obtain ⟨hp0, _, f, hf, hqv0⟩ := hni.1 v₀; let p₀ := pv v₀; change q v₀ = p₀ ^ f at hqv0
      have hp0P : p₀ ∈ P := mem_image_of_mem pv (hsub (mem_insert_self v₀ T))
      let M := m.factorization; let e := M p₀; let A := m.divisorsAntidiagonal.filter fun x ↦ ∃ k, (q v₀) ^ k = x.1
      have hsum : ∑ x ∈ m.divisorsAntidiagonal, N v₀ x.1 * (∏ v ∈ T, N v) x.2 = ∑ x ∈ A, N v₀ x.1 * (∏ v ∈ T, N v) x.2 :=
        (sum_filter_of_ne fun x _ hnz ↦ by by_contra hna; apply hnz; simp [N, ofPowerSeries_apply (hq1 v₀), Function.extend_apply' _ _ _ hna]).symm
      have hk_le {x : ℕ × ℕ} (hm : x.1 * x.2 = m) {k} (hk : (q v₀) ^ k = x.1) : k ≤ e := by
        have := (hp0.pow_dvd_iff_le_factorization hm0).mp ⟨x.2, by rw [pow_mul, ← hqv0, hk, hm]⟩; nlinarith
      have hA_card : A.card ≤ e + 1 :=
        ((card_le_card (t := (range (e + 1)).image fun k ↦ ((q v₀) ^ k, m / (q v₀) ^ k)) fun x hx ↦ by
          obtain ⟨hxd, k, hk⟩ := mem_filter.mp hx; have hm := (mem_divisorsAntidiagonal.mp hxd).1
          exact mem_image.mpr ⟨k, mem_range.mpr (by have := hk_le hm hk; omega),
            Prod.ext hk (by rw [hk, ← hm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (left_ne_zero_of_mul (hm.symm ▸ hm0)))])⟩).trans
          card_image_le).trans_eq (card_range _)
      let F (U : Finset (Pl K)) p := (M p + 1) ^ (2 * fc U p)
      have hterm (x : ℕ × ℕ) (hx : x ∈ A) : N v₀ x.1 * (∏ v ∈ T, N v) x.2 ≤ (e + 1) * ∏ p ∈ P, F T p := by
        obtain ⟨hxd, k, hk⟩ := mem_filter.mp hx; have hm := (mem_divisorsAntidiagonal.mp hxd).1
        have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul (hm.symm ▸ hm0)
        have hN0 : N v₀ x.1 ≤ e + 1 := by
          dsimp only [N]; rw [ofPowerSeries_apply (hq1 v₀), ← hk, (Nat.pow_right_injective (hq1 v₀)).extend_apply, coeff_mk]; have := hk_le hm hk; omega
        have hfac := (Nat.factorization_le_iff_dvd hx2 hm0).mpr ⟨x.1, by rw [mul_comm]; exact hm.symm⟩
        exact Nat.mul_le_mul hN0 ((ih ((subset_insert v₀ T).trans hsub) x.2 hx2).trans
          (prod_le_prod' fun p _ ↦ Nat.pow_le_pow_left (Nat.add_le_add_right (hfac p) 1) _))
      calc ∑ x ∈ m.divisorsAntidiagonal, N v₀ x.1 * (∏ v ∈ T, N v) x.2
          ≤ A.card * ((e + 1) * ∏ p ∈ P, F T p) := by rw [hsum]; exact (sum_le_sum hterm).trans (by rw [sum_const, smul_eq_mul])
        _ ≤ (e + 1) ^ 2 * ∏ p ∈ P, F T p := by rw [sq, mul_assoc]; exact Nat.mul_le_mul_right _ hA_card
        _ = ∏ p ∈ P, F (insert v₀ T) p := by
            rw [← mul_prod_erase P (F T) hp0P, ← mul_prod_erase P (F (insert v₀ T)) hp0P, ← mul_assoc]
            dsimp only [F, fc]
            rw [filter_insert, if_pos rfl, card_insert_of_notMem (fun h ↦ hv₀ (mem_filter.mp h).1),
              show 2 * ((T.filter fun v ↦ pv v = p₀).card + 1) = 2 + 2 * (T.filter fun v ↦ pv v = p₀).card by omega, pow_add]
            congr 1; exact prod_congr rfl fun p hp ↦ by rw [filter_insert, if_neg (mem_erase.mp hp).1.symm]
  rw [show ‖(E.LFunction n : ℂ)‖ = |(E.LFunction n : ℝ)| from Complex.norm_intCast _,
    show E.LFunction n = (∏ v ∈ S, ef v) n by
      rw [show E.LFunction = eulerProduct ef by dsimp only [LFunction, localEulerFactor, ef, q, ps]; congr 1; ext v; rw [res_card v]]
      exact (hS S le_rfl).symm]
  have hNle : ((∏ v ∈ S, N v) n : ℝ) ≤ B₀ ^ P₀ * (n : ℝ) ^ ε := by
    let e := n.factorization
    have h1 : (∏ v ∈ S, N v) n ≤ ∏ p ∈ P, (e p + 1) ^ (2 * d) :=
      (hNbound S Subset.rfl n hn).trans <| prod_le_prod' fun p hp ↦
        Nat.pow_le_pow_right (by omega) <| Nat.mul_le_mul_left 2 (hni.2 p _ (hPp p hp) (fun v hv ↦ (mem_filter.mp hv).2))
    have hple : ∏ p ∈ P, p ^ e p ≤ n :=
      ((prod_subset inter_subset_left fun p hp hni' ↦ by
        rw [Nat.factorization_eq_zero_of_not_dvd fun h ↦ hni' (mem_inter.mpr ⟨hp, Nat.mem_primeFactors.mpr ⟨hPp p hp, h, hn⟩⟩), pow_zero]).symm).trans_le <|
        (prod_le_prod_of_subset_of_one_le' inter_subset_right fun p hp _ ↦
          Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos).trans_eq (Nat.prod_factorization_pow_eq_self hn)
    have hpe : ∏ p ∈ P, (p : ℝ) ^ ((e p : ℝ) * ε) ≤ (n : ℝ) ^ ε := by
      rw [show ∏ p ∈ P, (p : ℝ) ^ ((e p : ℝ) * ε) = ((∏ p ∈ P, p ^ e p : ℕ) : ℝ) ^ ε by
        rw [Nat.cast_prod, ← Real.finsetProd_rpow P _ (fun _ _ ↦ by positivity)]
        exact prod_congr rfl fun p _ ↦ by rw [Nat.cast_pow, ← rpow_natCast, ← rpow_mul (Nat.cast_nonneg p)]]
      exact rpow_le_rpow (by positivity) (by exact_mod_cast hple) hε.le
    calc ((∏ v ∈ S, N v) n : ℝ) ≤ ∏ p ∈ P, (((e p : ℝ) + 1) ^ (2 * d)) := by exact_mod_cast h1
      _ ≤ ∏ p ∈ P, ((if p < P₀ then B₀ else 1) * (p : ℝ) ^ ((e p : ℝ) * ε)) :=
          prod_le_prod (fun _ _ ↦ by positivity) fun p hp ↦ hbern p (hPp p hp).two_le _
      _ = (∏ p ∈ P, if p < P₀ then B₀ else 1) * ∏ p ∈ P, (p : ℝ) ^ ((e p : ℝ) * ε) := prod_mul_distrib
      _ ≤ B₀ ^ P₀ * (n : ℝ) ^ ε := mul_le_mul (by
            rw [prod_ite, prod_const_one, mul_one, prod_const]
            exact pow_le_pow_right₀ hB0 ((card_le_card fun p hp ↦ mem_range.mpr (mem_filter.mp hp).2).trans (by rw [card_range])))
          hpe (by positivity) (by positivity)
  calc |((∏ v ∈ S, ef v) n : ℝ)| ≤ ((∏ v ∈ S, N v) n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := prod_abs_le_mul_rpow S (1 / 2 : ℝ) ef N hNb n
    _ ≤ (B₀ ^ P₀ * (n : ℝ) ^ ε) * (n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hNle (by positivity)
    _ = B₀ ^ P₀ * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) := by rw [rpow_add (by exact_mod_cast Nat.pos_of_ne_zero hn)]; ring

end NumberFieldLFunction

end OMA_ExactHasseNF

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H1_R1.H2 :=
  fun K _ _ E _ ε hε => OMA_ExactHasseNF.lfunction_le_cpow K E ε hε
