module

public import SigmaModel.Proofs.Pin.Lag.Expansion

/-! The separated and terminal lag terms of PinLagMoments, L4672–L4677. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.PinLag

variable {X : TorusChain} {n J : ℕ}
  {μ : Measure (X.LocHistory J n)} [IsProbabilityMeasure μ]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {p : ℝ} {a m k lag : ℕ}
  {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
  {f : ∀ j, X.Grp j → X.LocHistory J n → E}
  {w : X.LocHistory J n → ℝ}

/-- The conditional scalar weight estimate used on the future term. -/
structure ChordEstimate (μ : Measure (X.LocHistory J n)) (p : ℝ) (lag : ℕ)
    (w : X.LocHistory J n → ℝ) (A D : ℝ) : Prop where
  measurable : Measurable w
  nonneg : ∀ q, 0 ≤ w q
  bound : ∀ z : X.LocHistory J n → ℝ, X.IsLocFuture lag z →
    MemLp z (ENNReal.ofReal (2*p)) μ →
    MemLp (fun q => w q * z q) (ENNReal.ofReal p) μ ∧
      eLpNorm (fun q => w q * z q) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal A * eLpNorm z (ENNReal.ofReal p) μ +
        ENNReal.ofReal D * eLpNorm z (ENNReal.ofReal (2*p)) μ

omit [IsProbabilityMeasure μ] [SecondCountableTopology E] in
/-- The remote prediction of a separated field can be tested in the scalar estimate
by using its Euclidean norm. -/
theorem remote_separated {A D : ℝ} (S : ChordEstimate μ p lag w A D)
    (u : X.LocHistory J n → E) (hu : X.IsLocFuture lag u)
    (hu₁ : MemLp u (ENNReal.ofReal p) μ) (hu₂ : MemLp u (ENNReal.ofReal (2*p)) μ) :
    MemLp (fun q => w q • u q) (ENNReal.ofReal p) μ ∧
      eLpNorm (fun q => w q • u q) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal A * eLpNorm u (ENNReal.ofReal p) μ +
        ENNReal.ofReal D * eLpNorm u (ENNReal.ofReal (2*p)) μ := by
  obtain ⟨hm,hb⟩ := S.bound (fun q => ‖u q‖)
    ⟨hu.1.norm, fun q q' he => congrArg norm (hu.2 he)⟩ hu₂.norm
  obtain ⟨hm',he⟩ := weighted_norm S.measurable hu₁.aestronglyMeasurable S.nonneg hm
  refine ⟨hm', he.le.trans ?_⟩
  rwa [eLpNorm_norm _ hu₁.aestronglyMeasurable,
    eLpNorm_norm _ hu₂.aestronglyMeasurable] at hb

/-- At the terminal level the array is uniformly bounded and only the unconditional
moment of the chord weight is needed. -/
theorem remote_terminal {A D M : ℝ} (S : ChordEstimate μ p lag w A D) (hp : 0 < p)
    (hM : 0 ≤ M) (u : X.LocHistory J n → E)
    (hu : Measurable u) (hb : ∀ q, ‖u q‖ ≤ M) :
    MemLp (fun q => w q • u q) (ENNReal.ofReal p) μ ∧
      eLpNorm (fun q => w q • u q) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal M * (ENNReal.ofReal A + ENNReal.ofReal D) := by
  obtain ⟨hm,h⟩ := S.bound (fun _ => 1) ⟨measurable_const, fun _ _ _ => rfl⟩
    (memLp_const 1)
  simp only [mul_one] at hm h
  have hc (r : ℝ) (hr : 0 < r) :
      eLpNorm (fun _ : X.LocHistory J n => (1 : ℝ)) (ENNReal.ofReal r) μ = 1 := by
    rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr hr).ne' (IsProbabilityMeasure.ne_zero μ)]
    simp
  rw [hc p hp, hc (2*p) (by linarith), mul_one, mul_one] at h
  have hmeas : AEStronglyMeasurable (fun q => w q • u q) μ :=
    S.measurable.aestronglyMeasurable.smul hu.aestronglyMeasurable
  have hpoint : ∀ᵐ q ∂μ, ‖w q • u q‖ ≤ ‖M • w q‖ := ae_of_all _ fun q => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (S.nonneg q), smul_eq_mul,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM (S.nonneg q)), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hb q) (S.nonneg q)
  refine ⟨(hm.const_smul M).of_le hmeas hpoint, ?_⟩
  refine (eLpNorm_mono_ae hmeas hpoint).trans ?_
  change eLpNorm (M • w) _ _ ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hM]
  exact mul_le_mul' le_rfl h

omit [IsProbabilityMeasure μ] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
/-- The free prediction of a uniformly bounded endpoint has norm at most its row mass. -/
theorem terminal_prediction {M : ℝ} (x : X.Grp a)
    (hrow : ∑ y, |X.liftPred g C a m x y| ≤ M)
    (hf : ∀ q y, ‖f (a+m) y q‖ ≤ 1) (q : X.LocHistory J n) :
    ‖liftKernelAct (X.liftPred g C a m) (f (a+m)) x q‖ ≤ M := by
  unfold liftKernelAct
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun y _ => ?_).trans hrow
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hf q y) (abs_nonneg _)).trans_eq (mul_one _)

/-- Combine the lagged prediction and the short error sum. -/
theorem lagged_moment {A D M W R K : ℝ} {H F err : ℝ≥0∞}
    (S : ChordEstimate μ p lag w A D) (hp : 1 ≤ p)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hD : D ≤ A) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hW : 0 ≤ W) (hw : ∀ q, w q ≤ W) (hH : 1 ≤ H)
    (hRare : ENNReal.ofReal D * F ≤ ENNReal.ofReal R)
    (hShort : ENNReal.ofReal W * m * err ≤ ENNReal.ofReal K * H)
    (hlag : a+m = k ∨ lag ≤ a+m)
    (d : ∀ j, X.Grp j → X.LocHistory J n → E)
    (x : X.Grp a)
    (hrow : ∀ j ≤ m, ∑ y, |X.liftPred g C a j x y| ≤ M)
    (hfuture : ∀ y, X.IsLocFuture (a+m) (f (a+m) y))
    (hf : ∀ y, MemLp (f (a+m) y) (ENNReal.ofReal p) μ ∧
      eLpNorm (f (a+m) y) (ENNReal.ofReal p) μ ≤ H)
    (hf₂ : ∀ y, MemLp (f (a+m) y) (ENNReal.ofReal (2*p)) μ ∧
      eLpNorm (f (a+m) y) (ENNReal.ofReal (2*p)) μ ≤ F)
    (hterminal : a+m = k → ∀ q y, ‖f (a+m) y q‖ ≤ 1)
    (hd : ∀ j < m, ∀ y, MemLp (d (a+j) y) (ENNReal.ofReal p) μ ∧
      eLpNorm (d (a+j) y) (ENNReal.ofReal p) μ ≤ err)
    (he : f a x = liftKernelAct (X.liftPred g C a m) (f (a+m)) x +
      ∑ j ∈ Finset.range m, liftKernelAct (X.liftPred g C a j) (d (a+j)) x) :
    MemLp (fun q => w q • f a x q) (ENNReal.ofReal p) μ ∧
      eLpNorm (fun q => w q • f a x q) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (M * (2*A+R+K)) * H := by
  let u := liftKernelAct (X.liftPred g C a m) (f (a+m)) x
  let v := ∑ j ∈ Finset.range m, liftKernelAct (X.liftPred g C a j) (d (a+j)) x
  have hp' := ENNReal.one_le_ofReal.mpr hp
  have hu := prediction_future (g := g) (C := C) (l := a+m) a m _ hfuture x
  have hu₁ := liftKernelAct_memLp (X.liftPred g C a m) (f (a+m)) (fun y => (hf y).1) x
  have hu₂ := liftKernelAct_memLp (X.liftPred g C a m) (f (a+m)) (fun y => (hf₂ y).1) x
  have hremote : MemLp (fun q => w q • u q) (ENNReal.ofReal p) μ ∧
      eLpNorm (fun q => w q • u q) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal M * (ENNReal.ofReal A + ENNReal.ofReal A + ENNReal.ofReal R) * H := by
    rcases hlag with hk | hl
    · obtain ⟨hm,hb⟩ := remote_terminal S (by linarith) hM u hu.1
        (terminal_prediction x (hrow m le_rfl) (hterminal hk))
      refine ⟨hm,hb.trans ?_⟩
      calc
        _ ≤ ENNReal.ofReal M * (ENNReal.ofReal A + ENNReal.ofReal A) :=
          mul_le_mul' le_rfl (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hD))
        _ ≤ _ := by
          calc
            _ ≤ ENNReal.ofReal M *
                (ENNReal.ofReal A + ENNReal.ofReal A + ENNReal.ofReal R) :=
              mul_le_mul' le_rfl (le_add_right le_rfl)
            _ = (ENNReal.ofReal M *
                (ENNReal.ofReal A + ENNReal.ofReal A + ENNReal.ofReal R)) * 1 := by simp
            _ ≤ _ := mul_le_mul' le_rfl hH
    · have hu' : X.IsLocFuture lag u :=
        ⟨hu.1, fun q q' he => hu.2 fun j hj => he j (hl.trans hj)⟩
      obtain ⟨hm,hb⟩ := remote_separated S u hu' hu₁ hu₂
      refine ⟨hm,hb.trans ?_⟩
      have h₁ := kernel_moment hp' (X.liftPred g C a m) (f (a+m)) x
        (hrow m le_rfl) (fun y => (hf y).2)
      have h₂ := kernel_moment (ENNReal.one_le_ofReal.mpr (by linarith : 1 ≤ 2*p))
        (X.liftPred g C a m) (f (a+m)) x (hrow m le_rfl) (fun y => (hf₂ y).2)
      calc
        _ ≤ ENNReal.ofReal A * (ENNReal.ofReal M * H) +
            ENNReal.ofReal D * (ENNReal.ofReal M * F) :=
          add_le_add (mul_le_mul' le_rfl h₁) (mul_le_mul' le_rfl h₂)
        _ = ENNReal.ofReal M * (ENNReal.ofReal A * H + ENNReal.ofReal D * F) := by ring
        _ ≤ ENNReal.ofReal M * (ENNReal.ofReal A * H + ENNReal.ofReal R * H) :=
          mul_le_mul' le_rfl (add_le_add le_rfl
            (hRare.trans (by simpa using mul_le_mul' (le_refl (ENNReal.ofReal R)) hH)))
        _ ≤ _ := by
          rw [mul_assoc, add_mul, add_mul]
          exact mul_le_mul' le_rfl (add_le_add (le_add_right le_rfl) le_rfl)
  obtain ⟨hv,hvb⟩ := correction_moment hp' d a m x
    (fun j hj => hrow j hj.le) (fun j hj y => (hd j hj y).1)
    (fun j hj y => (hd j hj y).2)
  obtain ⟨hvm,hvmb⟩ := bounded_weight S.measurable hv S.nonneg hW hw
  have hvb' : eLpNorm (fun q => w q • v q) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal M * ENNReal.ofReal K * H := by
    calc
      _ ≤ ENNReal.ofReal W * (m * (ENNReal.ofReal M * err)) :=
        hvmb.trans (mul_le_mul' le_rfl hvb)
      _ = ENNReal.ofReal M * (ENNReal.ofReal W * m * err) := by ring
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul' (le_refl (ENNReal.ofReal M)) hShort
  have hsplit : (fun q => w q • f a x q) = (fun q => w q • u q) + (fun q => w q • v q) := by
    rw [he]
    funext q
    exact smul_add _ _ _
  rw [hsplit]
  refine ⟨hremote.1.add hvm, (eLpNorm_add_le hp').trans ?_⟩
  calc
    _ ≤ _ := add_le_add hremote.2 hvb'
    _ = ENNReal.ofReal (M * (2*A+R+K)) * H := by
      rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_add (by positivity) hK,
        ENNReal.ofReal_add (by positivity) hR, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
      norm_num
      ring

end SigmaModel.PinLag
