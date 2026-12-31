module

public import SigmaModel.Proofs.Count.RawTail.InputRegular
public import SigmaModel.Proofs.Count.RawKept.TowerNear

/-! Uniform comparison of the selections at fixed remaining depth, L7055–L7061 and
L7073–L7092. -/

public section

namespace SigmaModel.CountRawKept

open Filter

/-- The input distance between the towers is eventually below every positive threshold. -/
theorem eventually_small_power (C ρ t : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (ht : 0 < t) :
    ∃ i₀ : ℕ, ∀ i ≥ i₀, C * ρ ^ i ≤ t := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ').const_mul C
  rw [mul_zero] at h
  exact eventually_atTop.1 (h.eventually_le_const ht)

/-- A uniform comparison for any fixed selection on either the plane or a finite torus.
The reference depth, periods, pattern and tolerance precede the level threshold. -/
theorem selection_frame (hw : WeightContinuity.Stmt) :
    CountContinuityFrame fun {n} {_ _} _ T V Cl φ L H P Dlog W Kc C₀ =>
      CountDepthDomain n φ L H C₀ fun j U U' w _ =>
        ∀ (C : Finset (StepLabel Lattice Lattice))
          (D : Finset (StepLabel _ _)) (τ : ℝ), 0 < τ →
        ∃ i₀ : ℕ, ∀ i ≥ i₀, 0 < i →
          let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
          ∀ b : ℝ, s.InRange i b → ∀ a : CountRemainder n _,
            a.Admitted U turnCodes s i 8 64 2 w →
            let X := T.stepData Cl s i b W Kc
            let Y := V.stepData Cl s i b W Kc
            let Xp := X.onPlane a.bulk
            let Yp := Y.onPlane a.bulk
            let Xt := X.onTorus U U' a.smooth a.cover
            let Yt := Y.onTorus U U' a.smooth a.cover
            (Xp.ValidSel C → ((∀ l ∈ C, l.outs = ∅) →
              ∀ o ∈ Bg.Polymer.supportUnion Xp.supp C,
                Xp.T'.JetLe 7 Xp.u' o (Xp.selections.graph Xp.T' C)
                  (fun q => Xp.selections.weight C q - Yp.selections.weight C q) τ) ∧
                ∀ q, ‖Xp.selections.weight C q - Yp.selections.weight C q‖ ≤ τ) ∧
            (Xt.ValidSel D → ((∀ l ∈ D, l.outs = ∅) →
              ∀ o ∈ Bg.Polymer.supportUnion Xt.supp D,
                Xt.T'.JetLe 7 Xt.u' o (Xt.selections.graph Xt.T' D)
                  (fun q => Xt.selections.weight D q - Yt.selections.weight D q) τ) ∧
                ∀ q, ‖Xt.selections.weight D q - Yt.selections.weight D q‖ ≤ τ) := by
  intro n hn φ hφ Cl hCl
  obtain ⟨L₀, P₀, hw⟩ := hw n Cl hn hCl
  refine ⟨L₀, 1, one_pos, ?_⟩
  intro L hL hL2 hev T V hT hV σ rate C ρ hrate hC hρ hρ' hco hdiff
  obtain ⟨W₀, hW₀, hw⟩ := hw L hL σ C rate hrate
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, hw⟩ := hw W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, hw⟩ := hw Kc hKc
  refine ⟨max 3 K, max P₀ 1001, le_max_left _ _, lt_max_of_lt_right (by norm_num), ?_⟩
  intro C' hC' P Dlog hP hDl
  obtain ⟨H₁, hH₁, hw⟩ := hw P ((le_max_left _ _).trans hP)
  have hP1 : 1000 < P := by linarith [(le_max_right P₀ 1001).trans hP]
  obtain ⟨H₂, hH₂, hO⟩ := CountRawTail.countStepOver n L hn hL2 φ hφ P Dlog hP1
  refine ⟨max H₁ H₂, hH₂.trans_le (le_max_right _ _), ?_⟩
  intro H hH e v hf
  have hH1 := (le_max_left _ _).trans hH
  have hH2 := (le_max_right _ _).trans hH
  intro j hj G G' _ _ _ _ U U' w w' hc hl hl' hww hm hm' Cp Ct τ hτ
  obtain ⟨tp, htp, hwp⟩ :=
    hw H hH1 j hj Lattice Lattice (ordinaryGrid φ L) Periods.plane Periods.plane Cp τ hτ
  obtain ⟨tt, htt, hwt⟩ :=
    hw H hH1 j hj G G' (ordinaryGrid φ L) U U' Ct τ hτ
  obtain ⟨i₀, hi₀⟩ := eventually_small_power C ρ (min tp tt) hρ.le hρ' (lt_min htp htt)
  refine ⟨i₀, ?_⟩
  intro i hi hi' s b hb a ha X Y Xp Yp Xt Yt
  have hsc := hO H hH2 i j hi' hj
  have hgrid (F : CountTower) (hF : F = T ∨ F = V) :
      F.formal.grid i = ordinaryGrid φ L := by
    rcases hF with rfl | rfl
    · rw [hT.2.1]; cases i with | zero => omega | succ i => rfl
    · rw [hV.2.1]; cases i with | zero => omega | succ i => rfl
  have hreg (F : CountTower) (hF : F = T ∨ F = V) :
      let Z := F.stepData Cl s i b W Kc
      F.formal.sym = turnCodes ∧ Z.IsRegular Cl n L σ C W Kc P H j := by
    have hcoef : CoefBound (F.formal.poly i) σ C := by
      rcases hF with rfl | rfl
      · exact (hco i).1
      · exact (hco i).2
    have hFreg : F.formal.IsRegular Cl F.form (fun i => (F.formal.ops i).cov) F.root := by
      rcases hF with rfl | rfl
      · exact hT.2.2.2
      · exact hV.2.2.2
    refine ⟨?_, ?_⟩
    · rcases hF with rfl | rfl
      · exact hT.2.2.1
      · exact hV.2.2.1
    · have hh := hFreg.isRegular_stepData (s := s) (W := W) (Kc := Kc) (i := i) (b := b)
        (by rw [hgrid F hF]; exact .inl rfl) hcoef hb
      rwa [show s.N - i = j by change i + j - i = j; omega] at hh
  have hKw : K * s.M (i + 1) ≤ w' := by
    refine le_trans ?_ hm'
    have hM : s.M (i + 1) = stepM n L H (j - 1) := by
      change stepM n L H (i + j - (i + 1)) = _
      congr 1; omega
    rw [hM]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC') (Nat.cast_nonneg _)
  have hstep (F : CountTower) (hF : F = T ∨ F = V) :
      let Z := F.stepData Cl s i b W Kc
      (Z.onTorus U U' a.smooth a.cover).IsRegular 8 K (2 * 2 * s.δ i) (2 * 2 * s.ω i) true ∧
      (Z.onPlane a.bulk).IsRegular 8 K (2 * 2 * s.δ i) (2 * 2 * s.ω i) true := by
    intro Z
    have hover := hsc.2.2 b hb Z rfl (hgrid F hF) (hreg F hF).1 rfl rfl rfl rfl
      G G' U U' w w' K hc hl' hww hKw 8 64 2 (.inr rfl) (by norm_num) (by norm_num)
      (by norm_num) a ha
    obtain ⟨_, hbulk, hregular, _, hscale, _⟩ := hover
    exact ⟨hregular, (StepData.isOver_plane hbulk hscale).regular⟩
  have hn' := stepData_near hT hV hC.le hρ.le hρ'.le hdiff s i hi' b W Kc
  have hnear (t : ℝ) (ht : min tp tt ≤ t) : X.IsNear Y rate σ t := by
    have hle := (hi₀ i hi).trans ht
    obtain ⟨hs, ho, ⟨r, r', c, d, R, hS, hS', hr⟩, hp⟩ := hn'
    refine ⟨hs, ?_, ⟨r, r', c, d, R, hS, hS', fun i hi A => (hr i hi A).trans hle⟩,
      fun ij hij => ⟨(hp ij hij).1, fun A => ((hp ij hij).2 A).trans hle⟩⟩
    exact ⟨kernelLe_mono (fun _ _ => euclNorm_nonneg _) le_rfl hle hle ho.cov,
      kernelLe_mono (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
        le_rfl hle hle ho.pred,
      kernelLe_mono (fun x _ => by
        rcases x with x | x
        · exact Real.sqrt_nonneg _
        · exact euclNorm_nonneg _) le_rfl hle hle ho.isoM,
      kernelLe_mono (fun _ _ => euclNorm_nonneg _) le_rfl hle hle ho.isoN⟩
  refine ⟨?_, ?_⟩
  · intro hv
    exact hwp X Y (hgrid T (.inl rfl)) (hreg T (.inl rfl)).2 (hreg V (.inr rfl)).2
      (hnear tp (min_le_left ..)) ℂ a.bulkSmooth a.bulkCover _ _
      (hstep T (.inl rfl)).2 (hstep V (.inr rfl)).2 hv
  · intro hv
    exact hwt X Y (hgrid T (.inl rfl)) (hreg T (.inl rfl)).2 (hreg V (.inr rfl)).2
      (hnear tt (min_le_right ..)) ℂ a.smooth a.cover _ _
      (hstep T (.inl rfl)).1 (hstep V (.inr rfl)).1 hv

/-- One level threshold works for a finite set of fixed patterns. -/
theorem finite_threshold {ι : Type} (S : Finset ι) (P : ℕ → ι → Prop)
    (h : ∀ x ∈ S, ∃ i₀, ∀ i ≥ i₀, P i x) :
    ∃ i₀, ∀ i ≥ i₀, ∀ x ∈ S, P i x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨i₁, h₁⟩ := h x (Finset.mem_insert_self ..)
    obtain ⟨i₂, h₂⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    refine ⟨max i₁ i₂, fun i hi y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact h₁ i ((le_max_left ..).trans hi)
    · exact h₂ i ((le_max_right ..).trans hi) y hy

end SigmaModel.CountRawKept
