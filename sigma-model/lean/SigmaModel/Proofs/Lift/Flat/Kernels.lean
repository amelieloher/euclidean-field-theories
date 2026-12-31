module

public import SigmaModel.Statements.Lift.Chart
import SigmaModel.Proofs.Spin.Smoothing.Kernel
import SigmaModel.Proofs.Obs.Fold.NormalEquations
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Kernel estimates for LiftFlatLinear (L3883–L3890)

Folding preserves the zero row sum of the compensated cutoff and contracts its
absolute row error. The averaging Gram matrix has uniformly bounded entries.
-/

public section

open scoped Matrix
open Filter

namespace SigmaModel.LiftFlatLinear

noncomputable section

private theorem abs_sum_fibres {U V : Type} [Fintype V] (p : U → V) {f : U → ℝ}
    (hf : Summable (fun u => |f u|)) :
    (∑ y : V, |∑' u : {u // p u = y}, f u|) ≤ ∑' u, |f u| := by
  rw [← (hf.hasSum.tsum_fiberwise p).tsum_eq, tsum_fintype]
  apply Finset.sum_le_sum
  intro y _
  have hsub : Summable (fun u : {u // p u = y} => ‖f u‖) := by
    simp only [Real.norm_eq_abs]
    exact hf.subtype (fun u => p u = y)
  change |∑' u : {u // p u = y}, f u| ≤ ∑' u : {u // p u = y}, |f u|
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub

private theorem conv_abs_fold {G : Type} [Fintype G] [AddCommGroup G]
    (T : Periods G) {κ : Lattice → ℝ} (h : Summable fun z => |κ z|) (x : G) :
    (∑ y, |foldKernel T.lift T.proj (convKer κ) x y|) ≤ ∑' z, |κ z| := by
  let e := Equiv.subRight (T.lift x)
  calc
    _ ≤ ∑' z, |κ (e z)| := abs_sum_fibres T.proj (e.summable_iff.mpr h)
    _ = _ := e.tsum_eq (fun z => |κ z|)

private theorem conv_zero_fold {G : Type} [Fintype G] [AddCommGroup G]
    (T : Periods G) {κ : Lattice → ℝ} (h : HasSum κ 0) (x : G) :
    ∑ y, foldKernel T.lift T.proj (convKer κ) x y = 0 := by
  let e := Equiv.subRight (T.lift x)
  have hs : Summable (κ ∘ e) := e.summable_iff.mpr h.summable
  change (∑ y : G, ∑' z : {z // T.proj z = y}, κ (e z)) = 0
  calc
    _ = ∑' z, κ (e z) := by
      have hh := (hs.hasSum.tsum_fiberwise T.proj).tsum_eq
      change (∑' y : G, ∑' z : {z // T.proj z = y}, κ (e z)) = ∑' z, κ (e z) at hh
      rwa [tsum_fintype] at hh
    _ = ∑' z, κ z := e.tsum_eq κ
    _ = 0 := h.tsum_eq

private theorem decay_le_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 1 ≤ Real.log b) (h : 1 ≤ a * Real.log b) :
    Real.exp (-a * (1 + Real.log b) ^ 5) ≤ b⁻¹ := by
  have hp : Real.log b ^ 2 ≤ (1 + Real.log b) ^ 5 := by
    calc
      _ ≤ (1 + Real.log b) ^ 2 :=
        pow_le_pow_left₀ (zero_le_one.trans hs) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  conv_rhs => rw [← Real.exp_log hb, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left hp ha.le
  have h₂ := mul_le_mul_of_nonneg_right h (zero_le_one.trans hs)
  nlinarith only [h₁, h₂]

theorem kinetic_budgets (F : FormClass) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧
      ∀ {n L : ℕ} [NeZero L] (D : LiftStepData n L), b₀ ≤ D.strength →
        IsForm F D.form →
        (∀ x, ∑ y, D.chart.kinetic x y = 0) ∧
        (∀ x, ∑ y, |D.chart.kinetic x y| ≤ K) ∧
        (∀ x, ∑ y, |D.chart.kinetic x y - D.fullKinetic x y| ≤ C * D.strength⁻¹) := by
  obtain ⟨a, C, ha, hC, hker⟩ := SpinActionKernelSpec.proof F
  let K := max F.upper 0 + C
  have hlog := (Real.tendsto_log_atTop.const_mul_atTop ha).eventually_ge_atTop (1 : ℝ)
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.mp hlog
  let b₀ := max b₁ (Real.exp 1 + 1)
  have hb₀ : Real.exp 1 < b₀ := (lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨K, C, by dsimp [K]; positivity, hC, b₀, hb₀, ?_⟩
  intro n L _ D hD hκ
  let T := (liftAux L D.strength).per 0
  let b := D.strength
  let σ := 1 + Real.log b
  let κ := D.form
  let J := spinActionKernel σ κ
  have hb : 0 < b := (Real.exp_pos 1).trans (hb₀.trans_le hD)
  have hs : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hb).mpr (hb₀.le.trans hD)
  have he := decay_le_inv ha hb hs (hb₁ b ((le_max_left _ _).trans hD))
  obtain ⟨_, hz, ht, htail⟩ := hker κ hκ σ (by dsimp [σ]; linarith)
  obtain ⟨r, c, hr, hc, hfull⟩ := ObsFold.conv_abs hκ
  have hrow := hfull.1 (0 : Lattice)
  simp only [convKer, sub_zero, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] at hrow
  have hfull_rows (x : (liftAux L D.strength).Grp 0) :
      ∑ y, |D.fullKinetic x y| ≤ max F.upper 0 := by
    have hh (S : Finset Lattice) : ∑ z ∈ S, |κ z| ≤ F.upper := by
      refine (Finset.sum_le_sum fun z _ => ?_).trans (hκ.decay S)
      exact le_mul_of_one_le_left (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg F.rate_pos.le (Real.sqrt_nonneg _)))
    exact (conv_abs_fold T hrow.1 x).trans
      ((Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) hh).trans (le_max_left _ _))
  have hdif (x : (liftAux L D.strength).Grp 0) :
      ∑ y, |D.chart.kinetic x y - D.fullKinetic x y| ≤ C * b⁻¹ := by
    have heq (y : (liftAux L D.strength).Grp 0) :
        D.chart.kinetic x y - D.fullKinetic x y =
          foldKernel T.lift T.proj (convKer (fun z => J z - κ z)) x y := by
      let e := Equiv.subRight (T.lift x)
      exact (((e.summable_iff.mpr hz.summable).subtype _).tsum_sub
        ((e.summable_iff.mpr hrow.1.of_abs).subtype _)).symm
    simp only [heq]
    exact (conv_abs_fold T ht x).trans
      (htail.trans (mul_le_mul_of_nonneg_left he hC.le))
  refine ⟨fun x => conv_zero_fold T hz x, ?_, hdif⟩
  intro x
  calc
    _ ≤ ∑ y, (|D.chart.kinetic x y - D.fullKinetic x y| + |D.fullKinetic x y|) := by
      apply Finset.sum_le_sum
      intro y _
      simpa only [sub_zero] using abs_sub_le (D.chart.kinetic x y) (D.fullKinetic x y) 0
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      have hb1 : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ((Real.one_le_exp (by norm_num)).trans
        (hb₀.le.trans hD))
      dsimp [K]
      linarith [hdif x, hfull_rows x, mul_le_of_le_one_right hC.le hb1]

private theorem ordinary_avg_budgets {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ}
    (h : (ordinaryGrid φ L).IsRegular A) :
    let g := ordinaryGrid φ L
    (∀ Y, Summable (fun x => |g.avg Y x|) ∧ (∑' x, |g.avg Y x|) ≤ max (A 0) 0) ∧
    (∀ x, Summable (fun Y => |g.avg Y x|) ∧ (∑' Y, |g.avg Y x|) ≤ max (A 0) 0) := by
  intro g
  have ho (x : Lattice) (hx : x ∉ g.block) : g.weight x = 0 := by
    have hne : g.index x ≠ 0 := fun hz => hx ((ObsFold.mem_block h.lawful x).mpr hz)
    simp [StepGrid.weight, StepGrid.rawWeight, hne]
  have hs : Summable (fun x : Lattice => |g.weight x|) :=
    summable_of_ne_finset_zero (s := g.block) fun x hx => by simp [ho x hx]
  have hb : (∑' x, |g.weight x|) ≤ max (A 0) 0 := by
    rw [tsum_eq_sum (s := g.block) (fun x hx => by simp [ho x hx])]
    exact (by simpa [latticeDiff] using h.diff_le [] g.block :
      ∑ x ∈ g.block, |g.weight x| ≤ A 0).trans (le_max_left _ _)
  constructor
  · intro Y
    let e := Equiv.subRight (g.mat *ᵥ Y)
    exact ⟨e.summable_iff.mpr hs, (e.tsum_eq _).le.trans hb⟩
  · intro x
    have hne (Y : Lattice) (hy : Y ≠ g.index x) : |g.avg Y x| = 0 := by
      rw [ObsFold.avg_eq_zero_of_index_ne (g := g) h.lawful hy.symm, abs_zero]
    refine ⟨summable_of_ne_finset_zero (s := {g.index x}) (by simpa using hne), ?_⟩
    rw [tsum_eq_single (g.index x) hne]
    exact (hs.le_tsum (x - g.mat *ᵥ g.index x) (fun _ _ => abs_nonneg _)).trans hb

theorem averaging_gram_bound {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} (hgrid : D.grid = ordinaryGrid φ L) (hg : D.grid.IsRegular A)
    (x y : (liftAux L D.strength).Grp 0) :
    |(D.chart.avgᵀ * D.chart.avg) x y| ≤ (max (A 0) 0) ^ 2 := by
  let T := (liftAux L D.strength).per 0
  let U := (liftAux L D.strength).per 1
  have hT : T.IsCoarse D.grid U := by
    rw [hgrid]
    let s := towerSide L (liftAuxSide D.strength) 1
    exact rectChain_isCompatible φ L s s 1 (fun _ hi => towerSide_eq_mul _ _ hi)
      (fun _ hi => towerSide_eq_mul _ _ hi) 0 Nat.zero_lt_one
  obtain ⟨_, hc⟩ := ordinary_avg_budgets (hgrid ▸ hg)
  have hcol (z : (liftAux L D.strength).Grp 0) :
      ∑ Y, |D.chart.avg Y z| ≤ max (A 0) 0 := by
    unfold LiftStepData.chart
    change (∑ Y, |foldKernel U.lift T.proj D.grid.avg Y z|) ≤ _
    change (∑ Y, |kerT (foldKernel U.lift T.proj D.grid.avg) z Y|) ≤ _
    rw [← ObsFold.fold_avg_transpose hg.lawful T U hT]
    have hh := hc (T.lift z)
    rw [← hgrid] at hh
    exact (abs_sum_fibres U.proj hh.1).trans hh.2
  have hpoint (Y : (liftAux L D.strength).Grp 1) :
      |D.chart.avg Y y| ≤ max (A 0) 0 :=
    (Finset.single_le_sum (fun z _ => abs_nonneg (D.chart.avg z y))
      (Finset.mem_univ Y)).trans (hcol y)
  change |∑ Y, D.chart.avg Y x * D.chart.avg Y y| ≤ _
  refine ((by simpa only [Real.norm_eq_abs] using
    norm_sum_le Finset.univ (fun Y => D.chart.avg Y x * D.chart.avg Y y)) :
      |∑ Y, D.chart.avg Y x * D.chart.avg Y y| ≤
        ∑ Y, |D.chart.avg Y x * D.chart.avg Y y|).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ ∑ Y, |D.chart.avg Y x| * max (A 0) 0 :=
      Finset.sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left (hpoint Y) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul, pow_two]; gcongr; exact hcol x

end

end SigmaModel.LiftFlatLinear
