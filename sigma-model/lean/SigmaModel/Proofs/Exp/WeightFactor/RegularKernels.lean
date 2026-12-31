module

public import SigmaModel.Proofs.Exp.WeightFactor.Kernels

/-! # Regular kernel entry distances for WeightFactorContinuity (L7073–L7078) -/

public section

namespace SigmaModel.WeightFactor

private theorem root_rows {O : StepOps Lattice Lattice} {g : StepGrid} {c B : ℝ}
    (hc : 0 ≤ c) (h : O.IsBounded g c B) :
    ∀ e, Summable (fun f => |O.root e f|) := fun e =>
  (absolute_row hc (fun _ _ => Real.sqrt_nonneg _) h.root e).1

private theorem root'_rows {O : StepOps Lattice Lattice} {g : StepGrid} {c B : ℝ}
    (hc : 0 ≤ c) (h : O.IsBounded g c B) :
    ∀ e, Summable (fun f => |O.root' e f|) := fun e =>
  (absolute_row hc (fun _ _ => Real.sqrt_nonneg _) h.root' e).1

private theorem isoM_rows {O : StepOps Lattice Lattice} {g : StepGrid} {c B : ℝ}
    (hc : 0 ≤ c) (h : O.IsBounded g c B) :
    ∀ e, Summable (fun f => |O.isoM e f|) := by
  intro e
  cases e with
  | inl e =>
    exact (absolute_row hc (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
      h.isoM_fine e).1
  | inr e =>
    exact (absolute_row hc (fun _ _ => Real.sqrt_nonneg _) h.isoM_coarse e).1

private theorem isoN_rows {O : StepOps Lattice Lattice} {g : StepGrid} {c B : ℝ}
    (hc : 0 ≤ c) (h : O.IsBounded g c B) :
    ∀ e, Summable (fun f => |O.isoN e f|) := fun e =>
  (absolute_row hc (fun _ _ => Real.sqrt_nonneg _) h.isoN e).1

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- All the truncated and folded root and isometry entries of regular nearby steps
satisfy the input tolerance. -/
theorem folded_entry_bounds {X Y : StepOn 𝕜 n G G'} (h : Common X Y)
    {Cl : StepClass} {a U W Kc P H t : ℝ} {σ : ℕ → ℕ → ℝ} {L k : ℕ}
    (hCl : Cl.IsValid) (ha : 0 ≤ a)
    (hNear : X.toStepData.IsNear Y.toStepData a σ t)
    (hX : X.toStepData.IsRegular Cl n L σ U W Kc P H k)
    (hY : Y.toStepData.IsRegular Cl n L σ U W Kc P H k) :
    (∀ e f, |X.ker.root e f - Y.ker.root e f| ≤ t) ∧
    (∀ e f, |X.ker.root' e f - Y.ker.root' e f| ≤ t) ∧
    (∀ e f, |X.ker.isoM e f - Y.ker.isoM e f| ≤ t) ∧
    (∀ e f, |X.ker.isoN e f - Y.ker.isoN e f| ≤ t) := by
  obtain ⟨hR, hR'⟩ := root_distance hNear hX hY ha
  obtain ⟨_, _, _, _, hOX, _⟩ := hX.kernels
  obtain ⟨_, _, _, _, hOY, _⟩ := hY.kernels
  have hM (e : RowOf Lattice ⊕ Lattice) :
      (∑' f, |X.O.isoM e f - Y.O.isoM e f|) ≤ t :=
    (absolute_row ha (fun e f => by
      cases e <;> exact Real.sqrt_nonneg _) hNear.ops.isoM e).2
  have hN (e : RowOf Lattice ⊕ Lattice) :
      (∑' f, |X.O.isoN e f - Y.O.isoN e f|) ≤ t :=
    (absolute_row ha (fun _ _ => Real.sqrt_nonneg _) hNear.ops.isoN e).2
  refine ⟨fun e f => entry_le_of_row (ker_root_difference h
    (root_rows hCl.c_pos.le hOX.bounded) (root_rows hCl.c_pos.le hOY.bounded)
    (fun e => (hR e).2) e) f, ?_, ?_, ?_⟩
  · exact fun e f => entry_le_of_row (ker_root'_difference h
      (root'_rows hCl.c_pos.le hOX.bounded) (root'_rows hCl.c_pos.le hOY.bounded)
      (fun e => (hR' e).2) e) f
  · exact fun e f => entry_le_of_row (ker_isoM_difference h
      (isoM_rows hCl.c_pos.le hOX.bounded) (isoM_rows hCl.c_pos.le hOY.bounded) hM e) f
  · exact fun e f => entry_le_of_row (ker_isoN_difference h
      (isoN_rows hCl.c_pos.le hOX.bounded) (isoN_rows hCl.c_pos.le hOY.bounded) hN e) f

end SigmaModel.WeightFactor
