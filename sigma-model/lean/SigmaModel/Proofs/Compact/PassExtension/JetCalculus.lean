module

public import SigmaModel.Proofs.Compact.PassExtension.JetFields
public import SigmaModel.Proofs.Compact.PassExtension.Counts

/-! Uniform finite sums and scalar composition estimates for CompactPassJets, P2:L1510. -/

public section

namespace SigmaModel.CompactPass
open Compact LiftFlatScore Filter Set

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Uniform composition with a fixed smooth function on a ball of possible input values. -/
theorem uniform_comp (f : F → G) (hf : ContDiff ℝ (↑(⊤ : ENat)) f) (A : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (u : E → F) (w : E), JetAt 9 u w A → JetAt 9 (f ∘ u) w B := by
  obtain ⟨C, hC, h⟩ := Tools.jetAt_comp_compact (g := f) 9
    (isCompact_closedBall (0 : F) A) (fun y _ => hf.contDiffAt.of_le (by simp))
  refine ⟨C * (max 1 A) ^ 9, ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (le_max_left _ _))
  · intro E _ _ u w hu
    apply h hu
    simpa [Metric.mem_closedBall, dist_zero_right, norm_iteratedFDeriv_zero] using
      hu.norm_le 0 (by norm_num)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem weighted_sum_jet {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → E → Z)
    (w : E) (A B : ℝ) (hA : 0 ≤ A) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hs : ∑ i ∈ s, c i ≤ B) (hf : ∀ i ∈ s, JetAt 9 (f i) w A) :
    JetAt 9 (fun z => ∑ i ∈ s, c i • f i z) w (B * A) := by
  have h := JetAt.sum s (fun i hi => (hf i hi).smul (c i))
  refine h.mono ?_
  simp only [Real.norm_eq_abs]
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hA
  calc
    _ = ∑ i ∈ s, c i := Finset.sum_congr rfl (fun i hi => abs_of_nonneg (hc i hi))
    _ ≤ _ := hs

theorem scale_jet {f : E → ℝ} {w : E} {A C : ℝ}
    (h : JetAt 9 f w A) (c : ℝ) (hc : |c| ≤ C) :
    JetAt 9 (fun z => c * f z) w (C * A) := by
  have h' := (h.smul c).mono (mul_le_mul_of_nonneg_right hc h.nonneg)
  simpa [Real.norm_eq_abs, smul_eq_mul] using h'

variable {g : Grid} {n : ℕ}

theorem mean_jet (φ : ℝ → ℝ) (hg : g.Legal) (hL : 10 ≤ g.L)
    (hφ : IsBump φ) (w : Joint g n) (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ x, JetAt 9 (fun z : Joint g n => fineSpin z x) w A) (Y : g.Y) :
    JetAt 9 (fun z : Joint g n => ambientMean φ (fineSpin z) Y) w A := by
  simpa [ambientMean] using weighted_sum_jet Finset.univ (g.Q φ Y)
    (fun x z => fineSpin z x) w A 1 hA (fun x _ => CompactMargins.Q_nonneg g hφ Y x)
    (CompactMargins.Q_sum g hg hL hφ Y).le (fun x _ => hf x)

/-- All three fields occurring in a raw pass have uniform jets at a given ambient point. -/
structure FieldJets (D : RawData g n) (w : Joint g n) (A : ℝ) : Prop where
  fine : ∀ x, JetAt 9 (fun z : Joint g n => fineSpin z x) w A
  coarse : ∀ Y, JetAt 9 (fun z : Joint g n => coarseSpin z Y) w A
  centre : ∀ x, JetAt 9 (fun z : Joint g n => D.centreSpin z x) w A

theorem uniform_cost (n : ℕ) (d : Tests) (hd : d.Valid) (A H J : ℝ)
    (hA : 1 ≤ A) (hH : 0 ≤ H) (hJ : 0 ≤ J) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (g : Grid) (D : RawData g n), D.d = d →
      10 ≤ g.L → IsBump D.φ → D.A.Bounds →
      (∀ a, ∑ e, D.A.H a e ≤ H) → (∀ a, ∑ x, D.A.J a x ≤ J) →
      ∀ (w : Joint g n), FieldJets D w A →
        (∀ Y, 1 / 2 ≤ ‖ambientMean D.φ (fineSpin w) Y‖) →
        ∀ θ : ℝ, 1 / 2 ≤ θ → θ ≤ 2 → ∀ j,
          JetAt 9 (fun z => D.cost θ j (fineSpin z) (coarseSpin z) (D.centreSpin z)) w B := by
  have hδ : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨P, hP, hpen⟩ := uniform_comp
    (fun z : Amb n => d.B d.δ ‖z‖) (penalty_norm_smooth d hδ n) (A + A)
  obtain ⟨R, hR, hres⟩ := uniform_comp
    (fun z : Amb n => d.B (d.kpen * d.δ) ‖z‖)
    (penalty_norm_smooth d (mul_pos hd.2.1 hδ) n) (A + A)
  obtain ⟨T, hT, hhat⟩ := Tools.jetAt_normalize_annulus (b := A) 9
    (a := 1 / 2) (by norm_num)
  let U := T * (max 1 A) ^ (2 * 9 + 1)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  obtain ⟨N, hN, hnoise⟩ := uniform_comp
    (fun z : Amb n => d.B (d.h * d.δ) ‖z‖)
    (penalty_norm_smooth d (mul_pos hd.1 hδ) n) (A + U)
  let K := max P (max R N)
  have hK : 1 ≤ K := hP.trans (le_max_left _ _)
  let B := (H + J + 4) * K
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith) hK
  refine ⟨B, hB, ?_⟩
  intro g D hd' hL hφ halloc hHm hJm w hs hm θ hθ hθ' j
  subst d
  have hb (e : Bond g.coarse) : JetAt 9
      (fun z : Joint g n => D.d.B D.d.δ ‖coarseSpin z e.1 - coarseSpin z e.tip‖) w K :=
    (hpen _ w ((hs.coarse e.1).sub (hs.coarse e.tip))).mono (le_max_left _ _)
  have hr (x : g.X) : JetAt 9 (fun z : Joint g n => D.d.B (D.d.kpen * D.d.δ)
      ‖fineSpin z x - D.centreSpin z x‖) w K :=
    (hres _ w ((hs.fine x).sub (hs.centre x))).mono
      ((le_max_left R N).trans (le_max_right _ _))
  have hi (a : g.InputChord) : JetAt 9 (fun z : Joint g n =>
      D.d.B (g.inputScale D.d a * D.d.δ) ((fun a : g.InputChord => match a with
        | .inl e => ‖fineSpin z e.1 - fineSpin z e.tip‖
        | .inr Y => ‖coarseSpin z Y - hat (ambientMean D.φ (fineSpin z) Y)‖) a)) w K := by
    cases a with
    | inl e =>
      change JetAt 9 (fun z : Joint g n =>
        D.d.B (1 * D.d.δ) ‖fineSpin z e.1 - fineSpin z e.tip‖) w K
      rw [one_mul]
      exact (hpen _ w ((hs.fine e.1).sub (hs.fine e.tip))).mono (le_max_left P (max R N))
    | inr Y =>
      have hmean := mean_jet D.φ D.legal hL hφ w A (by linarith) hs.fine Y
      have hx : ‖ambientMean D.φ (fineSpin w) Y‖ ≤ A := by
        simpa [norm_iteratedFDeriv_zero] using hmean.norm_le 0 (by norm_num)
      have hread : JetAt 9 (fun z : Joint g n => hat (ambientMean D.φ (fineSpin z) Y)) w U :=
        hhat hmean (hm Y) hx
      exact (hnoise _ w ((hs.coarse Y).sub hread)).mono
        ((le_max_right R N).trans (le_max_right _ _))
  have hcost : JetAt 9
      (fun z : Joint g n => (match j with
      | .inl a => (∑ e, D.A.H a e * D.d.B D.d.δ ‖coarseSpin z e.1 - coarseSpin z e.tip‖) +
          (∑ x, D.A.J a x * D.d.B (D.d.kpen * D.d.δ)
            ‖fineSpin z x - D.centreSpin z x‖) -
          D.d.B (g.inputScale D.d a * D.d.δ) ((fun a : g.InputChord => match a with
            | .inl e => ‖fineSpin z e.1 - fineSpin z e.tip‖
            | .inr Y => ‖coarseSpin z Y - hat (ambientMean D.φ (fineSpin z) Y)‖) a)
      | .inr (.inl (.inl e)) => D.d.B D.d.δ ‖coarseSpin z e.1 - coarseSpin z e.tip‖ / 4
      | .inr (.inl (.inr (.inl e))) => (θ - 1 / 4 - ∑ a, D.A.H a e) *
          D.d.B D.d.δ ‖coarseSpin z e.1 - coarseSpin z e.tip‖
      | .inr (.inl (.inr (.inr x))) => (1 - ∑ a, D.A.J a x) *
          D.d.B (D.d.kpen * D.d.δ) ‖fineSpin z x - D.centreSpin z x‖
      | .inr (.inr _) => 0)) w B := by
    match j with
    | .inl a =>
      have h₁ := weighted_sum_jet Finset.univ (D.A.H a) _ w K H (by linarith)
        (fun e _ => (halloc.1 a e).2) (hHm a) (fun e _ => hb e)
      have h₂ := weighted_sum_jet Finset.univ (D.A.J a) _ w K J (by linarith)
        (fun x _ => (halloc.2.1 a x).2) (hJm a) (fun x _ => hr x)
      have h := ((h₁.add h₂).sub (hi a)).mono
        (show H * K + J * K + K ≤ B by dsimp [B]; nlinarith)
      simpa only [smul_eq_mul] using h
    | .inr (.inl (.inl e)) =>
      have h := (scale_jet (hb e) (1 / 4) (C := 1) (by norm_num)).mono
        (show 1 * K ≤ B by dsimp [B]; nlinarith)
      simpa only [div_eq_mul_inv, one_div, one_mul, mul_comm] using h
    | .inr (.inl (.inr (.inl e))) =>
      have hp : 0 ≤ ∑ a, D.A.H a e := Finset.sum_nonneg fun a _ => (halloc.1 a e).2
      have hh := halloc.2.2.1 e
      have ha : |θ - 1 / 4 - ∑ a, D.A.H a e| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      exact (scale_jet (hb e) _ ha).mono (by dsimp [B]; nlinarith)
    | .inr (.inl (.inr (.inr x))) =>
      have hp : 0 ≤ ∑ a, D.A.J a x := Finset.sum_nonneg fun a _ => (halloc.2.1 a x).2
      have hh := halloc.2.2.2 x
      have ha : |1 - ∑ a, D.A.J a x| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      exact (scale_jet (hr x) _ ha).mono (by dsimp [B]; nlinarith)
    | .inr (.inr _) =>
      exact (JetAt.const 9 (0 : ℝ) w).mono (by simpa using zero_le_one.trans hB)
  have h := scale_jet hcost D.d.ζ (C := 1) (by rw [abs_of_pos hd.2.2.1]; exact hd.2.2.2.1)
  match j with
  | .inl a => cases a <;> simpa only [RawData.cost, one_mul] using h
  | .inr (.inl (.inl e)) => simpa only [RawData.cost, one_mul] using h
  | .inr (.inl (.inr (.inl e))) => simpa only [RawData.cost, one_mul] using h
  | .inr (.inl (.inr (.inr x))) => simpa only [RawData.cost, one_mul] using h
  | .inr (.inr _) => simpa only [RawData.cost, one_mul] using h

end SigmaModel.CompactPass

