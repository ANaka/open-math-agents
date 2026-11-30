import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3
import Mathlib

/-!
Quadratic descent rank inequality for elliptic curves over a quadratic extension `F / K`.
-/

namespace OMA_QuadTwist

open WeierstrassCurve WeierstrassCurve.Affine
open Units (val_inv_eq_inv_val)

section VC

variable {F : Type*} [Field F]

abbrev tx (C : VariableChange F) (x : F) : F := (C.u : F) ^ 2 * x + C.r
abbrev ty (C : VariableChange F) (x y : F) : F := (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t

lemma vc_ns (W : Affine F) [W.IsElliptic] (C : VariableChange F) (x y : F) :
    W.Nonsingular (tx C x) (ty C x y) ↔ (C • W).Nonsingular x y := by
  have hu := C.u.ne_zero
  rw [← equation_iff_nonsingular, ← equation_iff_nonsingular, equation_iff', equation_iff']
  have h : ty C x y ^ 2 + W.a₁ * tx C x * ty C x y + W.a₃ * ty C x y -
      (tx C x ^ 3 + W.a₂ * tx C x ^ 2 + W.a₄ * tx C x + W.a₆) =
      (C.u : F) ^ 6 * (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
        (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    simp only [tx, ty, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
  change _ = 0 ↔ _ = 0; rw [h, mul_eq_zero, or_iff_right (pow_ne_zero 6 hu)]

lemma vc_negY (W : Affine F) (C : VariableChange F) (x y : F) :
    W.negY (tx C x) (ty C x y) = ty C x ((C • W).negY x y) := by
  simp only [tx, ty, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [C.u.ne_zero]; ring

lemma vc_slope [DecidableEq F] (W : Affine F) (C : VariableChange F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).Equation x₁ y₁) (h₂ : (C • W).Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).negY x₂ y₂)) :
    W.slope (tx C x₁) (tx C x₂) (ty C x₁ y₁) (ty C x₂ y₂) = (C.u : F) * (C • W).slope x₁ x₂ y₁ y₂ + C.s := by
  have hu := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (C • W).negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    obtain rfl := (Y_eq_of_X_eq h₁ h₂ rfl).resolve_right hy
    have hd : y₁ - (C • W).negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hd' : ty C x₁ y₁ - W.negY (tx C x₁) (ty C x₁ y₁) = (C.u : F) ^ 3 * (y₁ - (C • W).negY x₁ y₁) := by
      rw [vc_negY]; simp only [ty]; ring
    have hy' : ty C x₁ y₁ ≠ W.negY (tx C x₁) (ty C x₁ y₁) := sub_ne_zero.mp (hd' ▸ mul_ne_zero (pow_ne_zero 3 hu) hd)
    rw [slope_of_Y_ne rfl hy', slope_of_Y_ne rfl hy, hd']; field_simp [hu, hd]
    simp only [negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
  · have hx' : tx C x₁ ≠ tx C x₂ := fun h => hx <| sub_eq_zero.mp <|
      (mul_eq_zero.mp (show (C.u : F) ^ 2 * (x₁ - x₂) = 0 by simp only [tx] at h; linear_combination h)).resolve_left (pow_ne_zero 2 hu)
    rw [slope_of_X_ne hx', slope_of_X_ne hx, show tx C x₁ - tx C x₂ = (C.u : F) ^ 2 * (x₁ - x₂) by simp only [tx]; ring]
    simp only [ty]; field_simp [hu, sub_ne_zero.mpr hx]; ring

noncomputable def vcHom [DecidableEq F] (W : Affine F) [W.IsElliptic] (C : VariableChange F) :
    (C • W).Point →+ W.Point where
  toFun | .zero => .zero | .some x y h => .some (tx C x) (ty C x y) ((vc_ns W C x y).mpr h)
  map_zero' := rfl
  map_add' P Q := by
    have hu := C.u.ne_zero
    cases P with
    | zero => simp only [← Point.zero_def, zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp only [← Point.zero_def, add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).negY x₂ y₂
        · rcases hxy with ⟨rfl, rfl⟩
          rw [Point.add_of_Y_eq rfl rfl, Point.add_of_Y_eq rfl (vc_negY W C x₁ y₂).symm]; rfl
        · have hxy' : ¬(tx C x₁ = tx C x₂ ∧ ty C x₁ y₁ = W.negY (tx C x₂) (ty C x₂ y₂)) := fun ⟨hx, hy⟩ => by
            obtain rfl : x₁ = x₂ := sub_eq_zero.mp <| (mul_eq_zero.mp
              (show (C.u : F) ^ 2 * (x₁ - x₂) = 0 by simp only [tx] at hx; linear_combination hx)).resolve_left (pow_ne_zero 2 hu)
            rw [vc_negY] at hy
            exact hxy ⟨rfl, sub_eq_zero.mp <| (mul_eq_zero.mp
              (show (C.u : F) ^ 3 * (y₁ - (C • W).negY x₁ y₂) = 0 by simp only [ty] at hy; linear_combination hy)).resolve_left (pow_ne_zero 3 hu)⟩
          rw [Point.add_some hxy, Point.add_some hxy']; dsimp only; rw [Point.some.injEq, vc_slope W C h₁.1 h₂.1 hxy]
          set m := (C • W).slope x₁ x₂ y₁ y₂
          have hX : tx C ((C • W).addX x₁ x₂ m) = W.addX (tx C x₁) (tx C x₂) ((C.u : F) * m + C.s) := by
            simp only [tx, addX, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
          refine ⟨hX, ?_⟩
          rw [addY, addY, ← hX, show W.negAddY (tx C x₁) (tx C x₂) (ty C x₁ y₁) ((C.u : F) * m + C.s) =
            ty C ((C • W).addX x₁ x₂ m) ((C • W).negAddY x₁ x₂ y₁ m) by simp only [negAddY, ← hX, tx, ty]; ring, vc_negY]

lemma vcHom_inj [DecidableEq F] (W : Affine F) [W.IsElliptic] (C : VariableChange F) :
    Function.Injective (vcHom W C) := fun P Q h => by
  have hu := C.u.ne_zero
  cases P with
  | zero => cases Q with | zero => rfl | some _ _ _ => simp [vcHom] at h
  | some x₁ y₁ _ =>
    cases Q with
    | zero => simp [vcHom] at h
    | some x₂ y₂ _ =>
      simp only [vcHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Point.some.injEq] at h ⊢
      obtain rfl : x₁ = x₂ := sub_eq_zero.mp <| (mul_eq_zero.mp
        (show (C.u : F) ^ 2 * (x₁ - x₂) = 0 by simp only [tx] at h; linear_combination h.1)).resolve_left (pow_ne_zero 2 hu)
      exact ⟨rfl, sub_eq_zero.mp <| (mul_eq_zero.mp
        (show (C.u : F) ^ 3 * (y₁ - y₂) = 0 by simp only [ty] at h; linear_combination h.2)).resolve_left (pow_ne_zero 3 hu)⟩

end VC

lemma galois_inv {K F : Type*} [Field K] [Field F] [Algebra K F] [FiniteDimensional K F] [IsGalois K F]
    (hdeg : Module.finrank K F = 2) {d : K} (hd : ¬IsSquare d) {t : F} (ht2 : t ^ 2 = algebraMap K F d) :
    ∃ σ : F ≃ₐ[K] F, (∀ x, σ (σ x) = x) ∧ σ t = -t ∧ (∀ x, σ x = x ↔ x ∈ Set.range (algebraMap K F)) := by
  classical
  have hcard : Nat.card (F ≃ₐ[K] F) = 2 := by rw [IsGalois.card_aut_eq_finrank K F, hdeg]
  have : Finite (F ≃ₐ[K] F) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (F ≃ₐ[K] F) := Fintype.ofFinite _
  have hfc : Fintype.card (F ≃ₐ[K] F) = 2 := by rw [← Nat.card_eq_fintype_card, hcard]
  obtain ⟨σ, hne⟩ : ∃ σ : F ≃ₐ[K] F, σ ≠ 1 := by
    by_contra h; push Not at h
    have := (Fintype.card_le_one_iff_subsingleton (α := F ≃ₐ[K] F)).mpr ⟨fun a b => by rw [h a, h b]⟩; omega
  have hall : ∀ f : F ≃ₐ[K] F, f = 1 ∨ f = σ := fun f => by
    have hu : ({1, σ} : Finset (F ≃ₐ[K] F)) = Finset.univ := Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne.symm, hfc])
    simpa [← hu] using Finset.mem_univ f
  have hσ2 : σ * σ = 1 := (hall (σ * σ)).resolve_right fun h => hne (mul_left_cancel (h.trans (mul_one σ).symm))
  have hfix : ∀ x, σ x = x ↔ x ∈ Set.range (algebraMap K F) := fun x => by
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    exact ⟨fun hx f => (hall f).elim (fun h => h ▸ rfl) (fun h => h ▸ hx), fun hx => hx σ⟩
  refine ⟨σ, fun x => by change (σ * σ) x = x; rw [hσ2]; rfl, ?_, hfix⟩
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, ht2, AlgEquiv.commutes])).resolve_left fun h => by
    obtain ⟨s, hs⟩ := (hfix t).mp h
    exact hd ⟨s, (algebraMap K F).injective (by rw [map_mul, hs, ← sq, ht2])⟩

lemma rank_le_ker2 {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (Φ : M →ₗ[ℤ] N) (hker : ∀ x, Φ x = 0 → (2 : ℤ) • x = 0) : Module.rank ℤ M ≤ Module.rank ℤ N := by
  rw [Module.rank_def]
  refine ciSup_le fun ⟨s, hs⟩ => LinearIndependent.cardinal_le_rank (v := fun x : s => Φ x) ?_
  have hs' : LinearIndependent ℤ (fun x : s => (x : M)) := hs
  rw [linearIndependent_iff'] at hs' ⊢
  intro t g hg i hi
  have h2 := hker (∑ j ∈ t, g j • (j : M)) (by rw [map_sum]; simpa only [map_smul] using hg)
  rw [Finset.smul_sum] at h2
  have := hs' t (fun j => 2 * g j) (by simpa only [smul_smul] using h2) i hi; omega

lemma rank_prod_int {M N : Type} [AddCommGroup M] [AddCommGroup N] :
    Module.rank ℤ (M × N) = Module.rank ℤ M + Module.rank ℤ N := by
  let K := LinearMap.ker (LinearMap.fst ℤ M N)
  rw [← rank_quotient_add_rank_of_isDomain K,
    (LinearMap.quotKerEquivOfSurjective (LinearMap.fst ℤ M N) Prod.fst_surjective).rank_eq]
  congr 1
  exact (⟨⟨⟨fun x => x.1.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun y => ⟨(0, y), rfl⟩,
    fun ⟨⟨_, _⟩, h⟩ => by cases h; rfl, fun _ => rfl⟩ : K ≃ₗ[ℤ] N).rank_eq

theorem rank_le
    (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F) (v : WeierstrassCurve.VariableChange F)
    (hdeg : Module.finrank K F = 2) (hns : ¬ IsSquare d) (ht0 : t ≠ 0)
    (ht2 : t ^ 2 = algebraMap K F d)
    (hA : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve.Affine K).IsElliptic)
    (hD : (⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩ : WeierstrassCurve.Affine K).IsElliptic) :
    let A : WeierstrassCurve.Affine K := ⟨0, 0, 0, a, b⟩
    let D : WeierstrassCurve.Affine K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
    Module.finrank ℤ (v • (A⁄F)).toAffine.Point ≤
      Module.finrank ℤ A.Point + Module.finrank ℤ D.Point := by
  intro A D
  have : A.IsElliptic := hA; have : D.IsElliptic := hD
  have : (A⁄F).IsElliptic := by change (A.map (algebraMap K F)).IsElliptic; infer_instance
  have : (D⁄F).IsElliptic := by change (D.map (algebraMap K F)).IsElliptic; infer_instance
  have hv : Module.rank ℤ (v • (A⁄F)).toAffine.Point = Module.rank ℤ (A⁄F).Point := by
    refine le_antisymm ((vcHom (A⁄F) v).toIntLinearMap.rank_le_of_injective (vcHom_inj _ _)) ?_
    have hle := (vcHom (v • (A⁄F)) v⁻¹).toIntLinearMap.rank_le_of_injective (vcHom_inj _ _)
    rwa [inv_smul_smul] at hle
  rw [show Module.finrank ℤ (v • (A⁄F)).toAffine.Point = Module.finrank ℤ (A⁄F).Point from congrArg Cardinal.toNat hv]
  conv_rhs => rw [show A = A⁄K from A.map_id.symm, show D = D⁄K from D.map_id.symm]
  obtain ⟨σ, hσ2, hσt, hfix⟩ := galois_inv hdeg hns ht2
  let ιA : (A⁄K).Point →+ (A⁄F).Point := Point.baseChange K F
  have hιA : Function.Injective ιA := Point.map_injective (Algebra.ofId K F)
  let σp : (A⁄F).Point →+ (A⁄F).Point := Point.map σ.toAlgHom
  have hσp : ∀ P, σp (σp P) = P := fun P => by cases P with | zero => rfl | some x y h => simp [σp, Point.map_some, hσ2]
  let C : VariableChange F := ⟨(Units.mk0 t ht0)⁻¹, 0, 0, 0⟩
  have hCD : C • (A⁄F) = D⁄F := by
    ext <;> simp [variableChange_def, C, A, D, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    · left; rw [← ht2]; ring
    · left; rw [← ht2]; ring
  let tw : (D⁄F).Point →+ (A⁄F).Point := hCD ▸ vcHom (A⁄F) C
  have htw : Function.Injective tw := by
    have : ∀ (W : Affine F) (hW : C • (A⁄F) = W), Function.Injective (hW ▸ vcHom (A⁄F) C) := by rintro _ rfl; exact vcHom_inj _ _
    exact this _ hCD
  let ιD : (D⁄K).Point →+ (A⁄F).Point := tw.comp (Point.baseChange K F)
  have hιD : Function.Injective ιD := htw.comp (Point.map_injective (Algebra.ofId K F))
  have hA_d : ∀ P, σp P = P → ∃ R, ιA R = P := fun P hP => by
    cases P with
    | zero => exact ⟨0, map_zero _⟩
    | some x y h =>
      have hxy : σ x = x ∧ σ y = y := by simpa [σp, Point.map_some] using hP
      obtain ⟨x₀, hx₀⟩ := (hfix x).mp hxy.1; obtain ⟨y₀, hy₀⟩ := (hfix y).mp hxy.2
      refine ⟨.some x₀ y₀ ((A.baseChange_nonsingular (Algebra.ofId K F).injective x₀ y₀).mp
        (by change (A⁄F).Nonsingular (algebraMap K F x₀) (algebraMap K F y₀); rwa [hx₀, hy₀])), ?_⟩
      simp only [ιA, Point.baseChange, Point.map_some, Point.some.injEq]; exact ⟨hx₀, hy₀⟩
  have hD_d : ∀ Q, σp Q = -Q → ∃ S, ιD S = Q := fun Q hQ => by
    cases Q with
    | zero => exact ⟨0, map_zero _⟩
    | some x y h =>
      have hnY : (A⁄F).negY x y = -y := by simp [negY, A, WeierstrassCurve.baseChange]
      have hxy : σ x = x ∧ σ y = -y := (Point.some.injEq _ _ _ _ _ _).mp
        (show Point.some (σ x) (σ y) ((A.baseChange_nonsingular σ.toAlgHom.injective x y).mpr h) =
            Point.some x (-y) (by rw [← hnY]; exact ((A⁄F).nonsingular_neg x y).mpr h) by
          simpa only [σp, Point.map_some, AlgEquiv.coe_toAlgHom, Point.neg_some, hnY] using hQ)
      obtain ⟨x₀, hx₀⟩ := (hfix (t ^ 2 * x)).mp (by rw [map_mul, map_pow, hσt, hxy.1]; ring)
      obtain ⟨y₀, hy₀⟩ := (hfix (t ^ 3 * y)).mp (by rw [map_mul, map_pow, hσt, hxy.2]; ring)
      have htw' : (C • (A⁄F)).Nonsingular (t ^ 2 * x) (t ^ 3 * y) := (vc_ns (A⁄F) C _ _).mp <| by
        rwa [show tx C (t ^ 2 * x) = x by simp only [tx, C, val_inv_eq_inv_val, Units.val_mk0]; field_simp [ht0]; ring,
          show ty C (t ^ 2 * x) (t ^ 3 * y) = y by simp only [ty, C, val_inv_eq_inv_val, Units.val_mk0]; field_simp [ht0]; ring]
      have hnsD : (D⁄K).Nonsingular x₀ y₀ := (D.baseChange_nonsingular (Algebra.ofId K F).injective x₀ y₀).mp
        (by change (D⁄F).Nonsingular (algebraMap K F x₀) (algebraMap K F y₀); rw [hx₀, hy₀, ← hCD]; exact htw')
      refine ⟨.some x₀ y₀ hnsD, ?_⟩
      have hm : ∀ (W : Affine F) (hW : C • (A⁄F) = W) (u w : F) (huw : W.Nonsingular u w),
          (hW ▸ vcHom (A⁄F) C) (.some u w huw) = .some (tx C u) (ty C u w) ((vc_ns _ _ _ _).mpr (hW ▸ huw)) := by
        rintro _ rfl _ _ _; rfl
      change tw (Point.baseChange K F (.some x₀ y₀ hnsD)) = .some x y h
      rw [Point.baseChange, Point.map_some, hm (D⁄F) hCD]
      simp only [Point.some.injEq, tx, ty, C, val_inv_eq_inv_val, Units.val_mk0, mul_zero, zero_mul, add_zero]
      change (t⁻¹) ^ 2 * algebraMap K F x₀ = x ∧ (t⁻¹) ^ 3 * algebraMap K F y₀ = y
      rw [hx₀, hy₀]; constructor <;> field_simp [ht0]
  have exA : ∀ P, ∃ R, ιA R = P + σp P := fun P => hA_d _ (by rw [map_add, hσp, add_comm])
  have exD : ∀ P, ∃ S, ιD S = P - σp P := fun P => hD_d _ (by rw [map_sub, hσp, neg_sub])
  let dA : (A⁄F).Point →+ (A⁄K).Point :=
    ⟨⟨fun P => Classical.choose (exA P), hιA (by rw [Classical.choose_spec (exA 0), map_zero, map_zero, add_zero])⟩,
      fun P Q => hιA (by rw [Classical.choose_spec (exA (P + Q)), map_add ιA, Classical.choose_spec (exA P),
        Classical.choose_spec (exA Q), map_add σp]; abel)⟩
  let dD : (A⁄F).Point →+ (D⁄K).Point :=
    ⟨⟨fun P => Classical.choose (exD P), hιD (by rw [Classical.choose_spec (exD 0), map_zero, map_zero, sub_zero])⟩,
      fun P Q => hιD (by rw [Classical.choose_spec (exD (P + Q)), map_add ιD, Classical.choose_spec (exD P),
        Classical.choose_spec (exD Q), map_add σp]; abel)⟩
  have hker : ∀ P, LinearMap.prod dA.toIntLinearMap dD.toIntLinearMap P = 0 → (2 : ℤ) • P = 0 := fun P hP => by
    have h1 : dA P = 0 := congrArg Prod.fst hP; have h2 : dD P = 0 := congrArg Prod.snd hP
    have hs : P + σp P = 0 := by have h := Classical.choose_spec (exA P); change ιA (dA P) = _ at h; rw [h1, map_zero] at h; exact h.symm
    have hd : P - σp P = 0 := by have h := Classical.choose_spec (exD P); change ιD (dD P) = _ at h; rw [h2, map_zero] at h; exact h.symm
    rw [two_zsmul, show P + P = (P + σp P) + (P - σp P) by abel, hs, hd, add_zero]
  have hr : Module.rank ℤ (A⁄F).Point ≤ Module.rank ℤ (A⁄K).Point + Module.rank ℤ (D⁄K).Point :=
    (rank_le_ker2 _ hker).trans_eq rank_prod_int
  by_cases hfin : Module.rank ℤ (A⁄F).Point < Cardinal.aleph0
  · have hA' := lt_of_le_of_lt (ιA.toIntLinearMap.rank_le_of_injective hιA) hfin
    have hD' := lt_of_le_of_lt (ιD.toIntLinearMap.rank_le_of_injective hιD) hfin
    change Cardinal.toNat _ ≤ Cardinal.toNat _ + Cardinal.toNat _
    rw [← Cardinal.toNat_add hA' hD']; exact Cardinal.toNat_le_toNat hr (Cardinal.add_lt_aleph0 hA' hD')
  · rw [show Module.finrank ℤ (A⁄F).Point = 0 from Cardinal.toNat_eq_zero.mpr (Or.inr (le_of_not_gt hfin))]; exact Nat.zero_le _

end OMA_QuadTwist

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3.H1 :=
  fun K F _ _ _ _ _ _ _ _ _ _ a b d t v hdeg hns ht0 ht2 hA hD =>
    OMA_QuadTwist.rank_le K F a b d t v hdeg hns ht0 ht2 hA hD
