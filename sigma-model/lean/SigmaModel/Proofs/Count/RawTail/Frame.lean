module

public import SigmaModel.Proofs.Count.RawTail.InputRegular
public import SigmaModel.Statements.Exp.Main

/-! Common thresholds and the transport to fixed remaining depth, L7060–L7064. -/

public section

namespace SigmaModel.CountRawTail

/-- The normalizers are positive and are independent of the varying level at fixed depth. -/
theorem normalizers_pos {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {H P D : ℝ}
    (hH : 1 < H) (j : ℕ) :
    0 < stepDelta n L H D (j - 1) ∧ 0 < stepW n L H P (j - 1) := by
  have hγ : 0 ≤ stiffGamma n L := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    unfold stiffGamma
    exact div_nonneg (mul_nonneg (by linarith) hl) (by positivity)
  have hh : 1 < stepH n L H (j - 1) := by
    unfold stepH
    linarith [mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) (j - 1))]
  have hh0 : 0 < stepH n L H (j - 1) := zero_lt_one.trans hh
  exact ⟨div_pos (Real.rpow_pos_of_pos (Real.log_pos hh) _) (by positivity),
    Real.exp_pos _⟩

/-- Transfer any uniform estimate of a regular step to the two actual raw count steps,
with its derivative order eight and the output normalizers positive. -/
theorem frame_of_steps
    (Q : ∀ {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      StepOn ℂ n G G' → Prop)
    (h : ∀ n Cl, 3 ≤ n → Cl.IsValid →
      Uniformly n Cl fun _ K X₀ => ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G']
        (X : StepOn ℂ n G G') (δ κ : ℝ), X.toStepData = X₀ →
        X.IsRegular 8 K δ κ true → Q X) :
    CountContinuityFrame fun {n} {_ _} _ T V Cl φ L H P Dlog W Kc C₀ =>
      3 ≤ n ∧ 2 ≤ L ∧ 1 < H ∧
      CountDepthDomain n φ L H C₀ fun j U U' w _ =>
        ∀ i, 0 < i → let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
        ∀ b, s.InRange i b → ∀ a : CountRemainder n _,
          a.Admitted U turnCodes s i 8 64 2 w →
          ∀ F : CountTower, F = T ∨ F = V →
          let X := F.stepData Cl s i b W Kc
          Q (X.onPlane a.bulk) ∧ Q (X.onTorus U U' a.smooth a.cover) := by
  intro n hn φ hφ Cl hCl
  obtain ⟨m, L₀, P₀, h⟩ := h n Cl hn hCl
  refine ⟨L₀, 1, one_pos, ?_⟩
  intro L hL hL2 hev T V hT hV σ rate C ρ hrate hC hρ hρ' hco hdiff
  obtain ⟨W₀, hW₀, h⟩ := h L hL σ C
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨max 3 K, max P₀ 1001, le_max_left _ _, lt_max_of_lt_right (by norm_num), ?_⟩
  intro C' hC' P Dlog hP hDl
  obtain ⟨H₁, h⟩ := h P ((le_max_left _ _).trans hP)
  have hP1 : 1000 < P := by linarith [(le_max_right P₀ 1001).trans hP]
  obtain ⟨H₂, hH₂, hO⟩ := countStepOver n L hn hL2 φ hφ P Dlog hP1
  refine ⟨max H₁ H₂, hH₂.trans_le (le_max_right _ _), ?_⟩
  intro H hH e v hf
  have hH1 := (le_max_left _ _).trans hH
  have hH2 := (le_max_right _ _).trans hH
  refine ⟨hn, hL2, hH₂.trans_le hH2, ?_⟩
  intro j hj G G' _ _ _ _ U U' w w' hc hl hl' hww hm hm' i hi s b hb a ha F hF X
  have hsc := hO H hH2 i j hi hj
  have hFr : F.formal.sym = turnCodes ∧ F.formal.grid i = ordinaryGrid φ L ∧
      F.formal.IsRegular Cl F.form (fun i => (F.formal.ops i).cov) F.root ∧
      CoefBound (F.formal.poly i) σ C := by
    rcases hF with rfl | rfl
    · refine ⟨hT.2.2.1, ?_, hT.2.2.2, (hco i).1⟩
      rw [hT.2.1]; cases i with
      | zero => omega
      | succ i => rfl
    · refine ⟨hV.2.2.1, ?_, hV.2.2.2, (hco i).2⟩
      rw [hV.2.1]; cases i with
      | zero => omega
      | succ i => rfl
  obtain ⟨hsym, hgrid, hreg, hcoef⟩ := hFr
  have hXr : X.IsRegular Cl n L σ C W Kc P H j := by
    have := hreg.isRegular_stepData (s := s) (W := W) (Kc := Kc) (i := i) (b := b)
      (by rw [hgrid]; exact .inl rfl) hcoef hb
    rwa [show s.N - i = j by change i + j - i = j; omega] at this
  have hKw : K * s.M (i + 1) ≤ w' := by
    refine le_trans ?_ hm'
    have : s.M (i + 1) = stepM n L H (j - 1) := by
      change stepM n L H (i + j - (i + 1)) = _
      congr 1; omega
    rw [this]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC') (Nat.cast_nonneg _)
  have hover := hsc.2.2 b hb X rfl hgrid hsym rfl rfl rfl rfl G G' U U' w w' K hc hl' hww hKw
    8 64 2 (.inr rfl) (by norm_num) (by norm_num) (by norm_num) a ha
  obtain ⟨_, hbulk, htorus, _, hscale, _⟩ := hover
  have hplane := StepData.isOver_plane hbulk hscale
  have h := h H hH1 j hj X hXr
  exact ⟨h Lattice Lattice _ _ _ rfl hplane.regular, h G G' _ _ _ rfl htorus⟩

/-- Choose the cutoff using the positive fixed-depth normalizer. -/
theorem exists_cutoff (ε d : ℝ) (hε : 0 < ε) (hd : 0 < d) :
    ∃ A : ℕ, ENNReal.ofReal (1 / ((A : ℝ) + 1)) ≤
      ENNReal.ofReal ε * ENNReal.ofReal d := by
  obtain ⟨A, hA⟩ := exists_nat_gt (1 / (ε * d))
  refine ⟨A, ?_⟩
  rw [← ENNReal.ofReal_mul hε.le]
  apply ENNReal.ofReal_le_ofReal
  have hden : 0 < (A : ℝ) + 1 := by positivity
  apply (div_le_iff₀ hden).2
  have h := (div_lt_iff₀ (mul_pos hε hd)).1 hA
  nlinarith [mul_pos hε hd]

end SigmaModel.CountRawTail
