module

public import SigmaModel.Proofs.Obs.EdgeMap.MirrorAverage
public import SigmaModel.Proofs.Tools.EdgeSide.Correction

/-! Fixed-side Lipschitz bounds after averaging, L6799–L6805. -/

public section

namespace SigmaModel.ObsEdgeMap

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

/-- The entrywise bound needed for a fixed-side comparison. -/
abbrev ValueEstimate (g : StepGrid) (K : EdgeOf Lattice → EdgeOf Lattice → ℝ) (a M : ℝ) :=
  ∀ e f, |K e f| ≤ M*Real.exp (-a*(g.centreDist e.1 f.1/g.side))

theorem ValueEstimate.mono {g : StepGrid} {K : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    {a b M N : ℝ} (h : ValueEstimate g K a M) (hab : b ≤ a)
    (hM : 0 ≤ M) (hMN : M ≤ N) : ValueEstimate g K b N := by
  intro e f
  refine (h e f).trans ?_
  exact mul_le_mul hMN (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hab)
      (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))) (Real.exp_nonneg _) (hM.trans hMN)

theorem ValueEstimate.mean {g : StepGrid} {K L : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    {a M : ℝ} (hK : ValueEstimate g K a M) (hL : ValueEstimate g L a M) :
    ValueEstimate g (mean K L) a M := by
  intro e f
  rw [ObsEdgeMap.mean,abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  exact (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)).trans
    ((div_le_div_of_nonneg_right (add_le_add (hK e f) (hL e f)) (by norm_num)).trans_eq
      (by ring))

theorem ValueEstimate.turn {g : StepGrid} (hg : g.IsLawful)
    {K : EdgeOf Lattice → EdgeOf Lattice → ℝ} {a M : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (h : ValueEstimate g K a M) :
    ValueEstimate g (turnPull g K) a (M*Real.exp (2*a)) := by
  intro e f
  rw [turnPull_value_abs]
  exact (h _ _).trans ((mul_le_mul_of_nonneg_left (turn_edge_exp g hg ha e f) hM).trans_eq
    (by ring))

theorem ValueEstimate.turnAverage {g : StepGrid} (hg : g.IsLawful)
    {K : EdgeOf Lattice → EdgeOf Lattice → ℝ} {a M : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (h : ValueEstimate g K a M) :
    ValueEstimate g (turnAverage g K) a (M*Real.exp (2*a)^3) := by
  have h1 := h.turn hg ha hM
  have h2 := h1.turn hg ha (by positivity)
  have h3 := h2.turn hg ha (by positivity)
  have he : 1 ≤ Real.exp (2*a) := Real.one_le_exp (by positivity)
  let N := M*Real.exp (2*a)^3
  have h0' := h.mono (b := a) (N := N) le_rfl hM
    (le_mul_of_one_le_right hM (one_le_pow₀ he))
  have h1' := h1.mono (b := a) (N := N) le_rfl (by positivity) (by
    dsimp [N]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [pow_one] using pow_le_pow_right₀ he (show 1 ≤ (3:ℕ) by decide)) hM)
  have h2' := h2.mono (b := a) (N := N) le_rfl (by positivity) (by
    dsimp [N]
    rw [show M*Real.exp (2*a)*Real.exp (2*a) = M*Real.exp (2*a)^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he (by decide)) hM)
  have h3' := h3.mono (b := a) (N := N) le_rfl (by positivity) (by dsimp [N]; ring_nf; rfl)
  exact (h0'.mean h2').mean (h1'.mean h3')

theorem ValueEstimate.mirror {g : StepGrid} {K : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    {a M : ℝ} (h : ValueEstimate g.swapGrid K a M) :
    ValueEstimate g (mirrorPull K) a M := by
  intro e f
  rw [mirrorPull_apply]
  simpa only [swapEdge,centreDist_swap,show g.swapGrid.side = g.side from rfl] using
    h (swapEdge e) (swapEdge f)

theorem turnPull_sub (g : StepGrid) (K L : EdgeOf Lattice → EdgeOf Lattice → ℝ) :
    turnPull g (fun e f => K e f-L e f) = fun e f => turnPull g K e f-turnPull g L e f := by
  funext e f
  simp only [turnPull_apply,mul_sub]

theorem mean_sub {X Y : Type} (K L U V : X → Y → ℝ) :
    mean (fun e f => K e f-U e f) (fun e f => L e f-V e f) =
      fun e f => mean K L e f-mean U V e f := by
  funext e f
  simp only [mean]
  ring

theorem turnAverage_sub (g : StepGrid) (K L : EdgeOf Lattice → EdgeOf Lattice → ℝ) :
    turnAverage g (fun e f => K e f-L e f) =
      fun e f => turnAverage g K e f-turnAverage g L e f := by
  simp only [turnAverage,turnPull_sub,mean_sub]

theorem mirrorPull_sub (K L : EdgeOf Lattice → EdgeOf Lattice → ℝ) :
    mirrorPull (fun e f => K e f-L e f) = fun e f => mirrorPull K e f-mirrorPull L e f := by
  funext e f
  simp only [mirrorPull_apply]

theorem rawChosen_diff (A : ℕ → ℝ) (F : FormClass) (c B : ℝ) (hc : 0 < c) (hB : 0 < B) :
    ∃ a : ℝ, 0 < a ∧ ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∃ M : ℝ, 0 < M ∧
      ∀ (H K : Input A F c B) (t : ℝ), H.g=K.g → H.g.side=ℓ →
        FormDistLe H.κ K.κ F.rate t → H.β.DistLe K.β c t → H.β'.DistLe K.β' c t →
        ValueEstimate H.g (fun e f =>
          rawChosen A F c B H.g H.β H.β' e f-rawChosen A F c B K.g K.β K.β' e f) a (M*t) := by
  obtain ⟨a,ha,L,h⟩ := Tools.EdgeSide.correction_diff A F c B hc hB
  refine ⟨a,ha,L,?_⟩
  intro ℓ hℓ
  obtain ⟨M,hM,h⟩ := h ℓ hℓ
  refine ⟨M,hM,?_⟩
  intro H K t hg hside hκ hβ hβ' e f
  have h' := (h H K t hg hside hκ hβ hβ').2 H.inv K.inv
    H.inv_bound K.inv_bound H.inv_eq K.inv_eq e f
  rw [rawChosen_eq H,rawChosen_eq K]
  simp only [Input.rawMap,← hg,add_sub_add_left_eq_sub]
  exact h'

end SigmaModel.ObsEdgeMap
