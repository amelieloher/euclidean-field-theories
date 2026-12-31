module

public import SigmaModel.Proofs.Spin.MeanLinear.History
public import SigmaModel.Proofs.Spin.Prediction.Paths
public import SigmaModel.Proofs.Spin.Prediction.ChordBounds
public import SigmaModel.Proofs.Spin.Prediction.UniformRows
public import SigmaModel.Proofs.Cost.AngleTensor.PredictionData
public import SigmaModel.Proofs.Obs.Grid.GridInstances
public import SigmaModel.Statements.Obs.Edges

/-!
# Uniform inputs for the linear comparison
L3633–L3642. The strength monotonicity and regular-step constructor are adapted
from SigmaModel/Proofs/Spin/Means/AxisMoments.lean in the sigma-model repository.
-/

public section

namespace SigmaModel.SpinMeanLinear

open MeasureTheory SpinMeanProof SpinPredictionBounds
open scoped ENNReal NNReal

noncomputable section

theorem setup_mono_strength {n : ℕ} {φ : ℝ → ℝ} {K : StepRules}
    {s : StepScales n} {A : ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ} {β M₀ M₁ : ℝ}
    {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ}
    (h : SpinMeanSetup φ K s A F σpoly β M₀ b B Y κ C) (hM : M₀ ≤ M₁) :
    SpinMeanSetup φ K s A F σpoly β M₁ b B Y κ C := by
  obtain ⟨hg, hi, hf, ht, hs, hv, hc, hb, hP, hH, hsc⟩ := h
  obtain ⟨hs', hβ, hb₀, hclose⟩ := hsc
  exact ⟨hg, hi, hf, ht, hs, hv, hc, hb, hP, hH, hs', hβ, hb₀,
    fun i hi => ⟨(hclose i hi).1, (hclose i hi).2.1, (hclose i hi).2.2.trans hM⟩⟩

theorem regular_steps {g : ℕ → StepGrid} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {Ag : ℕ → ℝ} {F : FormClass} {c₀ c B : ℝ}
    {L₀ : ℕ} (root : (Lattice → ℝ) → EdgeCoef)
    (step : Bool → StepGrid → (Lattice → ℝ) → (Lattice → Lattice → ℝ) → StepOps Lattice Lattice)
    (hroot : ∀ κ, IsForm F κ → (root κ).IsRoot κ c₀ c B)
    (hroot₀ : (edgeScalar √(1-c₀)).IsRoot laplaceForm c₀ c B)
    (hstep : ∀ g first κ C, g.IsRegular Ag → L₀ ≤ g.side → IsForm F κ →
      IsForm F (g.nextForm C) → g.IsCovariance κ C → (first = true → κ = laplaceForm) →
      (step first g κ C).IsStep g C (if first then edgeScalar √(1-c₀) else root κ)
        (root (g.nextForm C)) ∧
      (step first g κ C).IsExact unitStep unitStep c₀ ∧
      (step first g κ C).IsBounded g c B ∧ (step first g κ C).IsCovariant g)
    (hg : ∀ i, (g i).IsRegular Ag ∧ L₀ ≤ (g i).side) (hbase : κ 0 = laplaceForm)
    (hf : ∀ i, IsForm F (κ i)) (ht : IsFreeTower g κ C) :
    ∀ i, (step (i = 0) (g i) (κ i) (C i)).IsRegularStep (g i) Ag F c₀ c B
      (κ i) (C i) (levelRoot c₀ root κ i) (levelRoot c₀ root κ (i+1)) := by
  have hlev (i : ℕ) : (levelRoot c₀ root κ i).IsRoot (κ i) c₀ c B := by
    unfold levelRoot
    split_ifs with hi
    · subst i; rw [hbase]; exact hroot₀
    · exact hroot _ (hf i)
  intro i
  have hf' : IsForm F ((g i).nextForm (C i)) := ht.next i ▸ hf (i+1)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hstep _ (i = 0) _ _ (hg i).1 (hg i).2 (hf i) hf'
    (ht.cov i) (fun hi => by rw [of_decide_eq_true hi]; exact hbase)
  have hfirst : (if decide (i = 0) = true then edgeScalar √(1-c₀) else root (κ i)) =
      levelRoot c₀ root κ i := by simp [levelRoot]
  have hnext : root (κ (i+1)) = levelRoot c₀ root κ (i+1) := by simp [levelRoot]
  rw [hfirst, ← ht.next i, hnext] at h₁
  exact ⟨(hg i).1, hf i, hf', ht.cov i, hlev i, ht.next i ▸ hlev (i+1), h₁,h₂,h₃,h₄⟩

/-- A fixed even exponent eventually lies in Loc's chord-moment range. -/
theorem chord_exponent_threshold (p : ℕ) : ∃ B : ℝ, 1 < B ∧
    ∀ b ≥ B, (p : ℝ) ≤ Real.log b ^ (3/2 : ℝ) := by
  let B := Real.exp (p+1)
  have hB : 1 < B := Real.one_lt_exp_iff.mpr (by positivity)
  refine ⟨B,hB,?_⟩
  intro b hb
  have hlog : (p : ℝ)+1 ≤ Real.log b := by
    simpa only [B,Real.log_exp] using Real.log_le_log (Real.exp_pos _) hb
  have hlog₁ : 1 ≤ Real.log b := by linarith
  calc
    (p : ℝ) ≤ Real.log b := by linarith
    _ = Real.log b ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlog₁ (by norm_num)

/-- The omitted sharp tail is smaller than the cubic noise budget. -/
theorem row_tail_threshold {a : ℝ} (ha : 0 < a) : ∃ b₀ : ℝ, 1 < b₀ ∧
    ∀ b ≥ b₀, Real.exp (-a*((spinRadius 1 b : ℝ)/10)) ≤ spinNoise b^3 := by
  obtain ⟨b₁,hb₁⟩ := Filter.eventually_atTop.mp
    (Tools.eventually_exp_log_le_rpow (show 0 < a/10 by positivity) 2 (p := 10) (by norm_num))
  refine ⟨max b₁ 2,by exact one_lt_two.trans_le (le_max_right _ _),?_⟩
  intro b hb
  have hb' : 1 < b := one_lt_two.trans_le ((le_max_right _ _).trans hb)
  have hrad : Real.log b^10 ≤ (spinRadius 1 b : ℝ) := by
    unfold spinRadius
    simp only [one_mul,Nat.ceil_natCast]
    exact Nat.le_ceil _
  have h₁ : Real.exp (-a*((spinRadius 1 b : ℝ)/10)) ≤
      Real.exp (-(a/10)*Real.log b^10) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hrad ha.le]
  have hg : 0 ≤ spinNoise b := (noise_pos (zero_lt_one.trans hb')).le
  have hg₁ : spinNoise b ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb'.le)
  have h₂ : b ^ (-(2 : ℝ)) = spinNoise b^4 := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two, ← inv_pow,
      show spinNoise b^4 = (spinNoise b^2)^2 by ring,
      noise_sq (zero_lt_one.trans hb')]
  refine h₁.trans ((hb₁ b ((le_max_left _ _).trans hb)).trans ?_)
  rw [h₂]
  nlinarith [mul_nonneg (pow_nonneg hg 3) (sub_nonneg.mpr hg₁)]

/-- From spatial nearest-neighbour bounds on a marginal to arbitrary lifted
chords on its terminal history, at a lower moment order. -/
theorem history_chords {n j : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ} (hn : 3 ≤ n) (hX : X.IsCompatible g j)
    (hr : ∀ i < j, (g i).IsRegular Ag ∧ 0 < b i)
    (k h : ℕ) (hj : j = k+h) (p : ℝ≥0) (q : ℕ)
    (hp : 1 ≤ p) (hpq : p ≤ q) (W : ℝ) (hW : 0 ≤ W)
    (hb : 0 ≤ spinNoise (b j))
    (hch : ∀ x (d : Fin 2), eLpNorm (fun z : Config (X.Grp j) n =>
      (z ((X.per j).proj (x+unitStep d)) : Amb n)-z ((X.per j).proj x))
      (ENNReal.ofReal q) (X.locMarginal g b β j) ≤ ENNReal.ofReal (W*spinNoise (b j))) :
    ∀ x y, SpinLpLe (X.locHistoryLaw (n := n) g b β (k+h)) p
      (terminalSpin X k h y-terminalSpin X k h x)
      (2*W*spinNoise (b (k+h))*euclNorm (y-x)) := by
  subst j
  let μ := X.locHistoryLaw (n := n) g b β (k+h)
  let J : Fin (k+h+1) := ⟨k+h,Nat.lt_succ_self _⟩
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn g Ag b β (k+h) X hX hr).1
  have hpres := Tools.history_level_measurePreserving (β := β) hn hX hr J
  have hf (x : Lattice) : StronglyMeasurable (terminalSpin (n := n) X k h x) := by
    unfold terminalSpin
    fun_prop
  have hedge (x : Lattice) (d : Fin 2) :
      eLpNorm (terminalSpin (n := n) X k h (x+unitStep d)-terminalSpin X k h x)
        (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (W*spinNoise (b (k+h))) := by
    let f := fun z : Config (X.Grp (k+h)) n =>
      (z ((X.per (k+h)).proj (x+unitStep d)) : Amb n)-z ((X.per (k+h)).proj x)
    have hf' : Continuous f := by dsimp [f]; fun_prop
    have hh : SpinLpLe (X.locMarginal g b β (k+h)) q f (W*spinNoise (b (k+h))) :=
      ⟨hf'.stronglyMeasurable, by simpa only [f, ENNReal.ofReal_natCast,
        ENNReal.coe_natCast] using hch x d⟩
    have hh' := hh.pullback hpres
    have hh'' : eLpNorm (terminalSpin (n := n) X k h (x+unitStep d)-terminalSpin X k h x)
        (q : ℝ≥0∞) μ ≤ ENNReal.ofReal (W*spinNoise (b (k+h))) := hh'.2
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hpq)).trans hh''
  intro x y
  refine ⟨(hf y).sub (hf x),?_⟩
  have hh := spatial_path_moment μ p hp (terminalSpin (n := n) X k h) hf
    (W*spinNoise (b (k+h))) (mul_nonneg hW hb) hedge x y
  convert hh using 1
  ring

end

end SigmaModel.SpinMeanLinear
