module

public import SigmaModel.Proofs.FormCalc.ScoreUpper.Labels
import SigmaModel.Proofs.Bg.Forms.Localisation.Cutoffs
import SigmaModel.Proofs.Bg.Forms.Localisation.Graphs
import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation
import SigmaModel.Proofs.Bg.Forms.SiteSplit.Cutoff

/-!
# The averaged cutoff trial for ScoreUpper (L5436–L5449)
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.ScoreUpperAux

open ScreenEnergy Bg

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

private theorem cut_add (f : ι → ℝ) (V W : FormSp ℝ ν 1) :
    cut f (V + W) = cut f V + cut f W := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [cut_ae f V, cut_ae f W, cut_ae f (V + W),
    Lp.coeFn_add V.val W.val, Lp.coeFn_add (cut f V).val (cut f W).val] with q hV hW hVW h₁ h₂
  apply PiLp.ext
  intro I
  change (cut f (V + W)).val q I = ((cut f V).val + (cut f W).val) q I
  rw [h₂, Pi.add_apply, PiLp.add_apply, hVW I, hV I, hW I]
  change _ * (V.val + W.val) q I = _
  rw [h₁, Pi.add_apply, PiLp.add_apply]
  ring

private theorem cut_smul (f : ι → ℝ) (c : ℝ) (V : FormSp ℝ ν 1) :
    cut f (c • V) = c • cut f V := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [cut_ae f V, cut_ae f (c • V),
    Lp.coeFn_smul c V.val, Lp.coeFn_smul c (cut f V).val] with q hV hCV h₁ h₂
  apply PiLp.ext
  intro I
  change (cut f (c • V)).val q I = (c • (cut f V).val) q I
  rw [h₂, Pi.smul_apply, PiLp.smul_apply, hCV I, hV I]
  change _ * (c • V.val) q I = _
  rw [h₁, Pi.smul_apply, PiLp.smul_apply]
  simp only [smul_eq_mul]
  ring

private theorem cut_zero (f : ι → ℝ) : cut (ν := ν) f 0 = 0 := by
  simpa using cut_smul f 0 (0 : FormSp ℝ ν 1)

private theorem cut_sum (f : ι → ℝ) (S : Finset ι) (V : ι → FormSp ℝ ν 1) :
    cut f (∑ x ∈ S, V x) = ∑ x ∈ S, cut f (V x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cut_zero]
  | insert x S hx ih => simp [Finset.sum_insert hx, cut_add, ih]

private theorem cut_avg (f : ι → ℝ) (x : ι) (V : FormSp ℝ ν 1) :
    cut (fun y => (f x + f y) / 2) V = (1 / 2 : ℝ) • (f x • V + cut f V) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [cut_ae f V, cut_ae (fun y => (f x + f y) / 2) V,
    Lp.coeFn_smul (f x) V.val, Lp.coeFn_add (f x • V.val) (cut f V).val,
    Lp.coeFn_smul (1 / 2 : ℝ) (f x • V.val + (cut f V).val)] with q h₁ h₂ h₃ h₄ h₅
  apply PiLp.ext
  intro I
  change (cut (fun y => (f x + f y) / 2) V).val q I =
    ((1 / 2 : ℝ) • (f x • V.val + (cut f V).val)) q I
  rw [h₂ I, h₅, Pi.smul_apply, PiLp.smul_apply, h₄, Pi.add_apply, PiLp.add_apply,
    h₃, Pi.smul_apply, PiLp.smul_apply, h₁ I]
  simp only [smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq]
  ring

theorem avg_codiff {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (hn : 2 ≤ n) (w f : ι → ℝ) (T : FormSp ℝ (expLaw U) 2)
    (D : ι → FormSp ℝ (expLaw U) 1) (E : ι → FormSp ℝ (expLaw U) 3)
    (hD : ∀ x, GraphAdjoint (extGraph ℝ (expLaw U) (siteSpeed x) 1) T (D x))
    (hE : ∀ x, WithLp.toLp 2 (T, E x) ∈ extGraph ℝ (expLaw U) (siteSpeed x) 2) :
    GraphAdjoint (extGraph ℝ (expLaw U) w 1) (avgCut f T)
      ((1 / 2 : ℝ) • ((∑ x, (w x * f x) • D x) + cut f (∑ x, w x • D x))) := by
  classical
  let := Codifferential.finite_expLaw hU.continuous
  let C := avgCut f T
  let C₂ := labelMul (fun l => avg f l ^ 2) (fun σ l => by rw [avg_symm f σ l]) T
  have hC := avgCut_ae f T
  have hC₂ := labelMul_ae (fun l => avg f l ^ 2)
    (fun σ l => by rw [avg_symm f σ l]) T
  choose d₁ d₂ e₁ e₂ hd₁ hd₂ he₁ he₂ _ _ using fun x =>
    Localisation.cutoff_site x (avg f) (avg_symm f) (hD x) (hE x) hC hC₂
  let D' := fun x => cut (fun y => (f x + f y) / 2) (D x)
  have hd' (x : ι) : GraphAdjoint (extGraph ℝ (expLaw U) (siteSpeed x) 1) C (D' x) := by
    have h := cut_ae (fun y => (f x + f y) / 2) (D x)
    exact (SiteCutoff.proof ℝ ι n 1 (expLaw U) x (avg f) (avg_symm f)
      T C (D x) (D' x) hC (by simpa [avg] using h)).1 (hD x)
  have h := (Localisation.recombine_sites hn hU w C D' e₁ hd' he₁).1
  have he : (∑ x, w x • D' x) =
      (1 / 2 : ℝ) • ((∑ x, (w x * f x) • D x) + cut f (∑ x, w x • D x)) := by
    simp only [D', cut_avg, smul_comm (w _) (1 / 2 : ℝ), smul_add, smul_smul]
    rw [cut_sum, ← smul_add, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [cut_smul]
    module
  simpa only [RCLike.ofReal_real_eq_id, id_eq, he] using h

end SigmaModel.FormCalc.ScoreUpperAux
