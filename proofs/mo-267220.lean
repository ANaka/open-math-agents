import OMAStatements.S_mo_267220

/- Original two-point counterexample and first-solve credit: xor2k, PR77131.
The previous shortening was by Ben McIlwain. Clopen evaluation separates the
mixture from all ergodic laws without classifying the laws themselves. -/
open MeasureTheory Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267220.main) := by
  intro h
  let X := ↥({(0 : ℝ), 1} : Set ℝ)
  let p : X := ⟨0, by simp⟩
  let q : X := ⟨1, by simp⟩
  let μ₀ : Measure X := (1 / 2 : ENNReal) • Measure.dirac p +
    (1 / 2 : ENNReal) • Measure.dirac q
  have hμ : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, ENNReal.inv_two_add_inv_two]⟩
  let μ : ProbabilityMeasure X := ⟨μ₀, hμ⟩
  have hp : IsClopen ({p} : Set X) := ⟨isClosed_singleton, isOpen_discrete _⟩
  have hc : Continuous (fun ν : ProbabilityMeasure X => ν {p}) :=
    continuous_iff_continuousAt.mpr fun _ =>
      ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id hp
  have hc' : Continuous (fun ν : ProbabilityMeasure X => (ν : Measure X) {p}) := by
    simpa only [Function.comp_def, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
      ENNReal.continuous_coe.comp hc
  have hz : IsClosed {ν : ProbabilityMeasure X |
      (ν : Measure X) {p} = 0 ∨ (ν : Measure X) {p} = 1} :=
    (isClosed_eq hc' continuous_const).union (isClosed_eq hc' continuous_const)
  have hs : {ν : ProbabilityMeasure X | Ergodic (Homeomorph.refl X) (ν : Measure X)} ⊆
      {ν : ProbabilityMeasure X | (ν : Measure X) {p} = 0 ∨ (ν : Measure X) {p} = 1} := by
    intro ν hν
    exact hν.toPreErgodic.prob_eq_zero_or_one (MeasurableSet.singleton p) rfl
  have hi : MeasurePreserving (Homeomorph.refl X) (μ : Measure X) (μ : Measure X) :=
    MeasurePreserving.id _
  have hm := closure_minimal hs hz (h X (Homeomorph.refl X) hi)
  change μ₀ {p} = 0 ∨ μ₀ {p} = 1 at hm
  have hpq : q ≠ p := fun e => one_ne_zero (congrArg Subtype.val e)
  norm_num [μ₀, Measure.dirac_apply, hpq] at hm

