import YMFlowBridge.Statements.Local

/-!
# Proof of T4.4a

Use T4.2 to enter the tag-agreement locus of T4.3 in route gauge.
The covariance in T4.1 transfers tag agreement to the original field.
-/

namespace Bridge.T4_4a

open YM YM.Lattice YM.RG YM.Wilson

theorem proof (h41 : T4_1.Stmt) (h42 : T4_2.Stmt) (h43 : T4_3.Stmt) : T4_4a.Stmt := by
  intro G C P hP
  have axisThreshold (i : Axis) : ∃ δ > 0, TagIndep (G := G) C P i δ := by
    obtain ⟨CB, hCB⟩ := h42 G P i
    obtain ⟨s, hs, hagree, _⟩ := h43 C P hP i
    let M := max CB 0 + 1
    have hM : 0 < M := add_pos_of_nonneg_of_pos (le_max_right CB 0) zero_lt_one
    have hCM : CB < M := (le_max_left CB 0).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    let δ := s / M
    have hδ : 0 < δ := div_pos hs hM
    have hsmall : CB * δ < s := calc
      CB * δ < M * δ := mul_lt_mul_of_pos_right hCM hδ
      _ = s := by rw [mul_comm]; exact div_mul_cancel₀ s hM.ne'
    refine ⟨δ, hδ, ?_⟩
    intro U hU l r z
    have hlinks : LinkSmall P i s (routeFixed U) := fun e he =>
      (hCB δ hδ.le U (fun p hp => (hU p hp).le) e he).trans_lt hsmall
    have heq := hagree (routeFixed U) hlinks l r z
    change coverPred C P i (gauge (routeGauge U) U) l r z =
      coverPred C P i (gauge (routeGauge U) U) (defaultTag P) (defaultTag P) P.center at heq
    have hcov := (h41 C P hP i).1 (routeGauge U) U
    rw [(hcov l r z).1, (hcov (defaultTag P) (defaultTag P) P.center).1] at heq
    exact mul_left_cancel (mul_right_cancel heq)
  choose δ hδ hagree using axisThreshold
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  refine ⟨δ i, hδ i, ?_⟩
  intro j U hU
  exact hagree j U (fun p hp => (hU p hp).trans_le (hi j (Finset.mem_univ j)))

end Bridge.T4_4a
