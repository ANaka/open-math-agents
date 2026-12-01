import OMAStatements.S_mo_55096

/- Original transposition construction and first-solve: marcusbuffett, PR61212.
The new argument uses equality on a dense set and Hausdorff uniqueness. -/

open OMA.S_mo_55096

def OMA.MetricCopy := ℝ

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_55096.main) := by
  intro hyp
  let d := (inferInstance : MetricSpace ℝ)
  let s := Equiv.swap (0 : ℝ) 1
  let e := MetricSpace.induced s s.injective d
  obtain ⟨m, j, _, _, h₀, h₁, _⟩ := hyp ℝ d e
  let : MetricSpace OMA.MetricCopy := m
  let f : ℝ → OMA.MetricCopy := id
  let g : ℝ → OMA.MetricCopy := s
  have hc : Continuous f := Metric.continuous_iff.mpr fun x ε hε => by
    obtain ⟨δ, hδ, h⟩ := h₀ x ε hε
    exact ⟨δ, hδ, fun y hy => (m.dist_comm x y) ▸ h y ((d.dist_comm y x) ▸ hy)⟩
  have hs : Continuous g := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨δ, hδ, h⟩ := h₁ (s x) ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    change m.dist (s y) (s x) < ε
    rw [m.dist_comm]
    apply h
    change dist (s (s x)) (s (s y)) < δ
    simpa [s, dist_comm] using hy
  have he := hc.ext_on ((dense_compl_singleton (0 : ℝ)).sdiff_singleton 1) hs (fun x hx => by
    exact (Equiv.swap_apply_of_ne_of_ne hx.1 hx.2).symm)
  have h : (0 : ℝ) = s 0 := congrFun he 0
  simp [s] at h
