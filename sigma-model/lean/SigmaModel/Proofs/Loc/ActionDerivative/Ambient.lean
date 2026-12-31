module

public import SigmaModel.Proofs.Loc.ActionDerivative.Energy
public import SigmaModel.Proofs.Loc.ActionDerivative.CompactIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Ambient extension of the pointwise observed density in
`LocActionDerivative` (L2721–L2726, L2742, L2760). -/

@[expose] public section

namespace SigmaModel.LocDerivative

open MeasureTheory

noncomputable section

variable {n : ℕ} (X : TorusChain)

def ambientTransition (g : StepGrid) (b : ℝ) (i : ℕ)
    (p : (X.Grp (i + 1) → Amb n) × (X.Grp i → Amb n)) : ℝ :=
  ∏ Y, g.blockKernel b (fun k => p.2 ((X.per i).siteOf g (X.per (i + 1)) Y k)) (p.1 Y)

theorem ambientTransition_smooth (hBlock : BlockKernel.Stmt) (hn : 2 ≤ n)
    {g : StepGrid} {A : ℕ → ℝ} {b : ℝ} (hg : g.IsRegular A) (hb : 0 < b) (i : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (ambientTransition (n := n) X g b i) := by
  classical
  unfold ambientTransition
  apply contDiff_prod
  intro Y _
  let p := fun z : (X.Grp (i + 1) → Amb n) × (X.Grp i → Amb n) =>
    ((fun k : g.block => z.2 ((X.per i).siteOf g (X.per (i + 1)) Y k)), z.1 Y)
  have hp : ContDiff ℝ (⊤ : ℕ∞) p := (contDiff_pi.mpr fun _ => by fun_prop).prodMk (by fun_prop)
  have h := (hBlock n g A b hn hg hb).1.comp hp
  convert h using 1
  funext z
  exact blockKernel_congr g b _ fun k hk => by simp [p, hk]

def ambientDensity (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) :
    (i : ℕ) → (X.Grp i → Amb n) → ℝ
  | 0, v => Real.exp (-ambientEnergy (X.per 0).proj β v)
  | i + 1, v => ∫ q, ambientDensity g b β i (Bg.ambientConfig q) *
      ambientTransition X (g i) (b i) i (v, Bg.ambientConfig q) ∂productUnif (X.Grp i) n

theorem ambientConfig_continuous {G : Type*} :
    Continuous (Bg.ambientConfig : Config G n → G → Amb n) := by
  unfold Bg.ambientConfig
  fun_prop

theorem ambientDensity_eq (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (q : Config (X.Grp i) n) :
    ambientDensity X g b β i (Bg.ambientConfig q) = X.observed g b (X.gibbs β) i q := by
  induction i with
  | zero =>
    change Real.exp (-ambientEnergy _ _ _) = Real.exp (-periodEnergy _ _ _)
    rw [ambientEnergy_eq]
  | succ i ih =>
    simp only [ambientDensity, ih, TorusChain.observed, StepGrid.observe, ambientTransition,
      Bg.ambientConfig]
    norm_cast

theorem ambientDensity_smooth_pos (hBlock : BlockKernel.Stmt) (hn : 2 ≤ n)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (A : ℕ → ℝ) (i : ℕ)
    (hsteps : ∀ k < i, (g k).IsRegular A ∧ 0 < b k) :
    ContDiff ℝ (⊤ : ℕ∞) (ambientDensity (n := n) X g b β i) ∧
      ∀ v : X.Grp i → Amb n, 0 < ambientDensity X g b β i v := by
  have hn₀ : 0 < n := by omega
  let _ := isProbabilityMeasure_sphUnif hn₀
  induction i with
  | zero =>
    exact ⟨(ambientEnergy_smooth _ _).neg.exp, fun _ => Real.exp_pos _⟩
  | succ i ih =>
    obtain ⟨hreg, hb⟩ := hsteps i (Nat.lt_succ_self i)
    obtain ⟨hs, hp⟩ := ih (fun k hk => hsteps k (Nat.lt_succ_of_lt hk))
    have hf : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (X.Grp (i + 1) → Amb n) × (X.Grp i → Amb n) =>
          ambientDensity X g b β i p.2 * ambientTransition X (g i) (b i) i p) :=
      (hs.comp contDiff_snd).mul (ambientTransition_smooth X hBlock hn hreg hb i)
    let μ := productUnif (X.Grp i) n
    have : IsProbabilityMeasure μ := by unfold μ productUnif; infer_instance
    refine ⟨(compact_integral μ hf ambientConfig_continuous).1, fun v => ?_⟩
    have hc := hf.continuous.comp ((continuous_const (y := v)).prodMk ambientConfig_continuous)
    refine integral_pos_compact μ hc fun q => mul_pos (hp _) ?_
    exact Finset.prod_pos fun Y _ => blockKernel_pos hn₀ hreg _ _ _

theorem partition_pos (hn : 0 < n) (β : ℝ) :
    0 < periodPartition (X.per 0).proj n β := by
  let _ := isProbabilityMeasure_sphUnif hn
  let μ := productUnif (X.Grp 0) n
  have : IsProbabilityMeasure μ := by unfold μ productUnif; infer_instance
  have hc := ((ambientEnergy_smooth (n := n) (X.per 0).proj β).neg.exp).continuous.comp
    ambientConfig_continuous
  have he (q : Config (X.Grp 0) n) : periodEnergy (X.per 0).proj β q =
      ambientEnergy (X.per 0).proj β (Bg.ambientConfig q) := (ambientEnergy_eq _ _ _).symm
  simp only [periodPartition, he]
  exact integral_pos_compact μ hc fun _ => Real.exp_pos _

end

end SigmaModel.LocDerivative
