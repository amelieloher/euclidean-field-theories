module

public import SigmaModel.Proofs.Mob.Radial.FixedMoment
public import SigmaModel.Proofs.Mob.Radial.TorusHistory
public import SigmaModel.Proofs.Mob.Nested.Mean
public import SigmaModel.Proofs.Mob.MeanCloseness.Norms

/-! The fixed-moment estimate on arbitrary admitted torus squares, L5261. -/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory SpinPredictionBounds Bg MobMeanProof
open scoped ENNReal NNReal

@[expose] def FixedTorusRadial : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∀ (Ψ : Amb n → Amb n) (ψ : ℝ → ℝ), MobRadialTest Ψ ψ → ∀ M : ℝ, 2 < M →
    ∃ Cgap : ℝ, 0 < Cgap ∧ ∀ p : ℝ, 2 ≤ p →
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ C₀ O ε →
    ∀ i, ∃ α : ℝ, ∀ k : ℕ, i ≤ k → k ≤ s.N → Bmin ≤ B k →
      Cgap * Real.log (B i) ≤ ((k-i:ℕ):ℝ) →

      ∀ (t w : ℕ) [NeZero t] [NeZero w], MobRectWindow L s.N k t w (B k) Pper →
      ∀ a : Site t w,
        let X := fun a' q => mobMean (mobAmplitude n β (B i)) (square a' (L^i)) q
        let E := fun q => mobAverage a (L^i) (L^(k-i))
          (fun a' => Ψ (X a' q)-α • X a' q)
        eLpNorm E (ENNReal.ofReal p) (torusLaw β t w n) ≤ ENNReal.ofReal (C*(B i)^(-M))

theorem fixed_torus (h : FixedMomentRadial) : FixedTorusRadial := by
  unfold FixedMomentRadial at h
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₀,hL₀,H⟩ := h n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨L₀,hL₀,?_⟩
  intro L _ hL hdy K A σ hA hK κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨H₀,hH₀,H⟩ := H L hL hdy K A σ hA hK κ C₀ O ε P D M₀ hP hM₀
  refine ⟨H₀,hH₀,?_⟩
  intro H₁ hH Ψ ψ hΨ M hM
  obtain ⟨Cgap,hCgap,H⟩ := H H₁ hH Ψ ψ hΨ M hM
  refine ⟨Cgap,hCgap,?_⟩
  intro p hp
  obtain ⟨C,Pmin,hC,hPmin,H⟩ := H p hp
  refine ⟨C,Pmin,hC,hPmin,?_⟩
  intro Pper hPper
  obtain ⟨Bmin,hBmin,H⟩ := H Pper hPper
  refine ⟨max Bmin (2*M₀+4),hBmin.trans_le (le_max_left _ _),?_⟩
  intro β b B Y s setup i
  obtain ⟨α,H⟩ := H β b B Y setup i
  refine ⟨α,?_⟩
  intro k hik hk hBk hg t w _ _ win a
  have hL₂ : 2 ≤ L := by omega
  have hremain r (hr : r ≤ k) := (setup.strength r (hr.trans hk)).2
  have hB r (hr : r ≤ k) : B k ≤ B r :=
    remaining_anti hn hL₂ (hremain r hr).1 (hremain k le_rfl).1 hr
  have hb r (hr : r ≤ k) : 0 < b r := by
    have hl := SpinPredictionBounds.log_comparison hM₀.le
      ((le_max_right _ _).trans (hBk.trans (hB r hr))) (hremain r hr).2
    linarith [hl.1]
  have hβ : 0 < β := by linarith [setup.beta_ge,hH₀.trans hH]
  let Z := mobAmplitude n β (B i)
  have hBi : 0 < B i := by linarith [hBmin.trans_le ((le_max_left _ _).trans
    (hBk.trans (hB i hik)))]
  have hZ : 0 < Z := by unfold Z mobAmplitude spinAmplitude; positivity
  obtain ⟨r,hr⟩ := win.2.2.2.2.2
  have htd : L^k ∣ t := (pow_dvd_pow L hr.1.le).trans hr.2.2.1
  have hwd : L^k ∣ w := (pow_dvd_pow L hr.1.le).trans hr.2.2.2.1
  obtain ⟨t',rfl⟩ := htd
  obtain ⟨w',rfl⟩ := hwd
  let : NeZero t' := ⟨fun he => (NeZero.ne (L^k*t')) (by rw [he,mul_zero])⟩
  let : NeZero w' := ⟨fun he => (NeZero.ne (L^k*w')) (by rw [he,mul_zero])⟩
  let S := towerSide L t' k
  let W := towerSide L w' k
  let X := rectChain S W
  have hS : S 0 = L^k*t' := by simp [S,towerSide]
  have hW : W 0 = L^k*w' := by simp [W,towerSide]
  have hwin : MobRectWindow L s.N k (S 0) (W 0) (B k) Pper := by rw [hS,hW]; exact win
  have hX : X.IsCompatible K.grid k := by
    rw [setup.grid]
    exact rectChain_isCompatible φ L S W k (fun _ hj => towerSide_eq_mul L _ hj)
      (fun _ hj => towerSide_eq_mul L _ hj)
  have hreg r (hr : r < k) : (K.grid r).IsRegular Ag ∧ 0 < b r :=
    ⟨by rw [setup.grid]; exact hK.1,hb r hr.le⟩
  have hnorm := H k hik hk ((le_max_left _ _).trans hBk) hg t' w' hwin 0
  have hht : L^k ≤ S 0 := by linarith [hwin.2.2.2.1]
  have hhw : L^k ≤ W 0 := hwin.2.2.2.2.1
  have hh := lifted_torus_lp (p := p.toNNReal) hn (NeZero.pos L) hik hht hhw hX hreg
    Z α (C*(B i)^(-M)) hZ Ψ hΨ.1 hnorm a
  rw [← ENNReal.ofReal_coe_nnreal,Real.coe_toNNReal _ (by linarith : 0 ≤ p)] at hh
  exact hh

end SigmaModel.MobRadialBounds
