module

public import Phi44.Proofs.P1.Couple.TunedLinkBounds
import Phi44.Proofs.P1.Couple.SpinLinkData
import Phi44.Proofs.P1.Couple.SpinLinkCovariance
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible

/-! Composition of the backward couplings on the tuned torus, with
the directional error estimate of paper line 3325. -/

namespace Phi44.Proofs

open Matrix MeasureTheory
open scoped ENNReal ContDiff

private theorem from_marginal_memLp {X : Type*} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {r : Ω → X → ℝ} (hr : Measurable r) {μ : Measure (X → ℝ)}
    (he : P.map r = μ) (x : X) (h : MemLp (fun z => z x) 2 μ) :
    MemLp (fun z => r z x) 2 P := by
  rw [← he] at h
  exact (memLp_map_measure_iff (measurable_pi_apply x).aestronglyMeasurable hr.aemeasurable).mp h

private theorem scalar_error {σ C γ r : ℝ} (hσ : 0 ≤ σ) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (_hr : 0 ≤ r) :
    (ENNReal.ofReal γ + ENNReal.ofReal σ * ENNReal.ofReal (5 * C * γ)) * ENNReal.ofReal r =
      ENNReal.ofReal ((1 + σ * (5 * C)) * (γ * r)) := by
  rw [← ENNReal.ofReal_mul hσ, ← ENNReal.ofReal_add hγ (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Descend through the actual tuned posterior kernels. A single law works
for every spin test and has the Gaussian with the spin covariance. -/
public theorem coupling_tuned_torus_directional (hOne : OneLink.Stmt) (hChain : LevelLawChain.Stmt)
    {D : TunedSetup} {g : ℝ} (hg : 0 < g) (T : TunedFlow D g) {M : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hExp : CouplingTunedExports T M C)
    (σ : ℝ) (hσ : 0 < σ) (hσspin : (48 : ℝ)⁻¹ ≤ σ)
    (hB : ∀ m ≤ M, CouplingLevelBounds T M m C σ)
    (hγ : ∀ m ≤ M, 0 < T.coup M m) :
    let N := D.side M
    let A := 1 + σ * (5 * C)
    ∃ P : Measure (TorusField N × TorusField N), IsProbabilityMeasure P ∧
      P.map Prod.fst = T.gibbs M ∧
      P.map Prod.snd = centredGaussian (covariance_secondMoments (T.gibbs M)) ∧
      ∀ v : TorusField N, eLpNorm (fun z => v ⬝ᵥ (z.1 - z.2)) 2 P ≤ ENNReal.ofReal
        (A * (g * Real.sqrt (∑ x, v x ^ 2) + ∑ i : Fin (M + 1), T.coup M i.val *
          Real.sqrt (∑ x, (couplingLevelCarry D.b D.Q M (T.lam M) g i.val
            (Nat.le_of_lt_succ i.isLt) *ᵥ v) x ^ 2))) := by
  intro N A
  classical
  let μ (i : ℕ) := levelLaw D.b D.Q M (T.lam M) g i
  let S (i : ℕ) := covariance_secondMoments (μ i)
  let H (i : ℕ) := flowEnergy D.b D.Q M (T.lam M) g i
  let V (i : ℕ) := fun φ => H i φ - 1 / 2 * (φ ⬝ᵥ ((S i)⁻¹ *ᵥ φ))
  let γ (i : ℕ) := T.coup M i
  let F (i : Fin (M + 1)) (v : TorusField N) :=
    couplingLevelCarry D.b D.Q M (T.lam M) g i.val (Nat.le_of_lt_succ i.isLt) *ᵥ v
  let B (i : Fin (M + 1)) (v : TorusField N) := γ i.val * Real.sqrt (∑ x, F i v x ^ 2)
  have hBpos (i : Fin (M + 1)) (v : TorusField N) : 0 ≤ B i v :=
    mul_nonneg (hγ _ (Nat.le_of_lt_succ i.isLt)).le (Real.sqrt_nonneg _)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hD (i : ℕ) (hi : i ≤ M) : HasGibbsDensity (H i) :=
    (hChain D.b D.Q M (T.lam M) g hg).2.1.1 i hi
  have hS (i : ℕ) (hi : i ≤ M) : (S i).PosDef :=
    coupling_level_secondMoments_posDef hChain hg hExp.moments i hi
  obtain ⟨hl, hspin⟩ := covariance_subGaussian_L2 hExp.moments
  have hAux : ∀ m (hm : m ≤ M),
      ∃ P : Measure (TorusField (levelSide D.Q D.b M m) × TorusField (levelSide D.Q D.b M m)),
        IsProbabilityMeasure P ∧ P.map Prod.fst = μ m ∧ P.map Prod.snd = centredGaussian (S m) ∧
        ∀ v : TorusField N,
          eLpNorm (fun z => F ⟨m, Nat.lt_succ_of_le hm⟩ v ⬝ᵥ (z.1 - z.2)) 2 P ≤
            ENNReal.ofReal (A * ∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) => m ≤ i.val), B i v) := by
    intro m hm
    induction hm using Nat.decreasingInduction with
    | self =>
      obtain ⟨hV, ⟨k, hk⟩, hgrad, hscore⟩ := (hB M le_rfl).regular
      have hterm (x : TorusField (levelSide D.Q D.b M M)) :
          1 / 2 * (x ⬝ᵥ ((S M)⁻¹ *ᵥ x)) + V M x = H M x := by dsimp only [V]; ring
      have hDen : HasGibbsDensity (fun x => 1 / 2 * (x ⬝ᵥ ((S M)⁻¹ *ᵥ x)) + V M x) := by
        simp_rw [hterm]
        exact hD M le_rfl
      have hLaw : linkLaw (S M) (V M) 0 = μ M := by
        simp only [linkLaw, sub_zero, hterm]
        rfl
      obtain ⟨P, hp, hPμ, hPG, hPc⟩ := coupling_apply_terminal_link hOne (S M) (hS M le_rfl)
        (V M) hV (k := k) hk hσ ((hB M le_rfl).terminal rfl) (hγ M le_rfl) _ hLaw hDen
        (hl M le_rfl) hgrad hscore
      refine ⟨P, hp, hPμ, hPG, fun v => (hPc _).trans_eq ?_⟩
      have hf : (Finset.univ.filter (fun i : Fin (M + 1) => M ≤ i.val)) = {⟨M, Nat.lt_succ_self M⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hi
          exact Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) hi)
        · rintro rfl
          exact le_rfl
      rw [hf, Finset.sum_singleton]
      exact scalar_error hσ.le hC (hγ M le_rfl).le (Real.sqrt_nonneg _)
    | of_succ j hj IH =>
      obtain ⟨P, hp, hPμ, hPG, hPc⟩ := IH
      let : IsProbabilityMeasure P := hp
      let U := couplingLevelBlock D.b D.Q M j hj
      let Aj := ((S j)⁻¹ + Uᵀ * U)⁻¹ * Uᵀ
      have hP' : P.map Prod.fst = ((gibbsLaw (H j)).prod (stdGaussianField (TorusSite (levelSide D.Q D.b M (j + 1))))).map
          (fun p => U *ᵥ p.1 + p.2) :=
        hPμ.trans (coupling_level_observation_law hChain hg j hj)
      have hG' : P.map Prod.snd = centredGaussian (U * S j * Uᵀ + 1) :=
        hPG.trans (congrArg centredGaussian (coupling_level_observation_covariance hChain hg hExp.moments j hj))
      have hUpper x := from_marginal_memLp measurable_fst hPμ x (hl (j + 1) hj x)
      obtain ⟨hV, ⟨k, hk⟩, hgrad, hscore⟩ := (hB j (Nat.le_of_succ_le hj)).regular
      have hH : Measurable (H j) := by
        have hV' : Measurable (V j) := hV.continuous.measurable
        have hq : Measurable (fun z : TorusField (levelSide D.Q D.b M j) => 1 / 2 * (z ⬝ᵥ ((S j)⁻¹ *ᵥ z))) := by
          unfold Matrix.mulVec dotProduct
          fun_prop
        convert hV'.add hq using 1
        funext z
        change H j z = V j z + 1 / 2 * (z ⬝ᵥ ((S j)⁻¹ *ᵥ z))
        dsimp only [V]
        ring
      obtain ⟨Q, hq, hQμ, hQG, hQc⟩ := coupling_apply_block_observation hOne U (S j)
        (hS j (Nat.le_of_succ_le hj)) (H j) hH (hD j (Nat.le_of_succ_le hj)) P hP' hG'
        k σ (γ j) (5 * C * γ j) hV hk hσ ((hB j (Nat.le_of_succ_le hj)).block hj)
        (hγ j (Nat.le_of_succ_le hj)) (hl j (Nat.le_of_succ_le hj)) hUpper hgrad hscore
      refine ⟨Q, hq, hQμ, hQG, fun v => (hQc _).trans ?_⟩
      let i₀ : Fin (M + 1) := ⟨j, by omega⟩
      let i₁ : Fin (M + 1) := ⟨j + 1, by omega⟩
      have he : Ajᵀ *ᵥ F i₀ v = F i₁ v := by
        let v₀ : TorusField (levelSide D.Q D.b M 0) := v
        change Ajᵀ *ᵥ (couplingLevelCarry D.b D.Q M (T.lam M) g j (Nat.le_of_succ_le hj) *ᵥ v₀) =
          couplingLevelCarry D.b D.Q M (T.lam M) g (j + 1) hj *ᵥ v₀
        have hCarry : Ajᵀ * couplingLevelCarry D.b D.Q M (T.lam M) g j (Nat.le_of_succ_le hj) =
            couplingLevelCarry D.b D.Q M (T.lam M) g (j + 1) hj :=
          coupling_level_block_carry hChain hg hExp.moments j hj
        rw [Matrix.mulVec_mulVec, hCarry]
      rw [he, scalar_error hσ.le hC (hγ j (Nat.le_of_succ_le hj)).le (Real.sqrt_nonneg _)]
      refine (add_le_add le_rfl (hPc v)).trans_eq ?_
      let s := Finset.univ.filter (fun i : Fin (M + 1) => j ≤ i.val)
      let s' := Finset.univ.filter (fun i : Fin (M + 1) => j + 1 ≤ i.val)
      have hErase : s.erase i₀ = s' := by
        ext i
        have hne : (i ≠ i₀) ↔ i.val ≠ j := not_congr
          ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
        simp only [s, s', Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hne]
        omega
      have hi₀ : i₀ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      rw [← ENNReal.ofReal_add (mul_nonneg hA (hBpos i₀ v))
        (mul_nonneg hA (Finset.sum_nonneg fun i _ => hBpos i v)), ← mul_add]
      change ENNReal.ofReal (A * (B i₀ v + ∑ i ∈ s', B i v)) = ENNReal.ofReal (A * ∑ i ∈ s, B i v)
      rw [← hErase]
      exact congrArg (fun x : ℝ => ENNReal.ofReal (A * x))
        (Finset.add_sum_erase s (fun i => B i v) hi₀)
  obtain ⟨P, hp, hPμ, hPG, hPc⟩ := hAux 0 (Nat.zero_le M)
  let : IsProbabilityMeasure P := hp
  obtain ⟨hCspin, hVs, hGrad, ⟨k, hk⟩, hScore⟩ := coupling_tuned_spin_score hChain hg T hC hExp
  let N₀ := levelSide D.Q D.b M 0
  let B₀ := smoothing N₀
  let C₀ : Matrix (TorusSite N₀) (TorusSite N₀) ℝ := covariance_secondMoments (T.gibbs M)
  let A₀ := (64 : ℝ) • (C₀⁻¹ + (64 : ℝ) • B₀)⁻¹
  have hObs : P.map Prod.fst = firstObservationLaw N₀ (T.lam M) g :=
    hPμ.trans (hChain D.b D.Q M (T.lam M) g hg).2.2.2.1
  have hGauss : P.map Prod.snd = centredGaussian (B₀ * C₀ * B₀ + (64 : ℝ)⁻¹ • B₀) := by
    have h := covariance_level_zero_moments hChain hg hspin
    have hB₀ : B₀ᵀ = B₀ := (referenceMatricesPosDef N₀).1.isHermitian.isSymm.eq
    change S 0 = B₀ * C₀ * B₀ᵀ + (64 : ℝ)⁻¹ • B₀ at h
    rw [hB₀] at h
    exact hPG.trans (congrArg centredGaussian h)
  have hForm : FormLE (C₀⁻¹ + (64 : ℝ) • B₀)⁻¹ (σ • (1 : Matrix (TorusSite N₀) (TorusSite N₀) ℝ)) := by
    intro w
    refine (coupling_spin_link_covariance_bound C₀ hCspin w).trans ?_
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hσspin (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  obtain ⟨Q, hq, hQμ, hQG, hQc⟩ := coupling_apply_first_observation (N := N₀) hOne (T.lam M) g hg C₀ hCspin
    P hObs hGauss k σ g (C * g) hVs hk hσ hForm hg hspin
    (fun x => from_marginal_memLp measurable_fst hPμ x (hl 0 (Nat.zero_le M) x)) hGrad hScore
  refine ⟨Q, hq, hQμ, hQG, fun v => (hQc v).trans ?_⟩
  have he : A₀ᵀ *ᵥ v = F ⟨0, Nat.zero_lt_succ M⟩ v := by
    rw [show A₀ᵀ = couplingLevelCarry D.b D.Q M (T.lam M) g 0 (Nat.zero_le M) from
      coupling_actual_carry_zero hChain hg hExp.moments hCspin]
  change _ + eLpNorm (fun z => (A₀ᵀ *ᵥ v) ⬝ᵥ (z.1 - z.2)) 2 P ≤ _
  rw [he]
  have hsum : (Finset.univ.filter (fun i : Fin (M + 1) => 0 ≤ i.val)) = Finset.univ := by simp
  have hr : 0 ≤ Real.sqrt (∑ x, v x ^ 2) := Real.sqrt_nonneg _
  have hfirst : (ENNReal.ofReal g + ENNReal.ofReal σ * ENNReal.ofReal (C * g)) *
      ENNReal.ofReal (Real.sqrt (∑ x, v x ^ 2)) ≤ ENNReal.ofReal (A * (g * Real.sqrt (∑ x, v x ^ 2))) := by
    have hc : C * g ≤ 5 * C * g := by nlinarith only [mul_nonneg hC hg.le]
    exact (mul_le_mul' (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hc))) le_rfl).trans_eq
      (scalar_error hσ.le hC hg.le hr)
  refine (add_le_add hfirst (hPc v)).trans_eq ?_
  rw [hsum, ← ENNReal.ofReal_add (by positivity) (mul_nonneg hA (Finset.sum_nonneg fun i _ => hBpos i v)),
    ← mul_add]

end Phi44.Proofs
