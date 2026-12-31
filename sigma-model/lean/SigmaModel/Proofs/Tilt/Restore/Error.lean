module

public import SigmaModel.Proofs.Tilt.Restore.Lift
public import SigmaModel.Proofs.Entropy.Windows.Square
public import SigmaModel.Proofs.Entropy.Windows.Mean
public import SigmaModel.Proofs.Cal.EntropyTransfer.Variation
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# The mean error in restoring the vertex kernels
For TiltTerminalRestore, P2:L5763–5766. Given the final spins the reference vertex variables are
independent. The windows are coloured so that windows of one colour are disjoint; the chain rule
and Pinsker's inequality bound the mean distance of the tilted windows from the restored ones by
`sqrt (N e / 2)`, where `N` is the number of colours and `e h²` bounds the entropy.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.TiltTerminalRestore

theorem restore_error {I J W V : Type*} [Fintype I] [Fintype J] [MeasurableSpace W]
    [MeasurableSpace V] [StandardBorelSpace V]
    (μ ρ : Measure (I → V)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {F : (I → V) → W} (hF : Measurable F)
    (back : Kernel W (I → V)) [IsMarkovKernel back]
    (site : I → Kernel W V) [∀ i, IsMarkovKernel (site i)]
    (hprod : ∀ w, back w = Measure.pi fun i => site i w)
    (hjoint : ρ.map F ⊗ₘ back = ρ.map (fun ω => (F ω, ω)))
    (B : J → Finset I) {N : ℕ} (col : J → Fin N)
    (hB : ∀ a b, a ≠ b → col a = col b → Disjoint (B a) (B b))
    (h : ℕ) (hh : 0 < h) (hJ : Fintype.card J ≤ h ^ 2) {e : ℝ} (he : 0 ≤ e)
    (hkl : klDiv μ ρ ≤ ENNReal.ofReal (e * (h : ℝ) ^ 2)) :
    (∑ j, Bg.tv (μ.map (fun ω (y : B j) => ω y.1))
        ((back ∘ₘ μ.map F).map (fun ω (y : B j) => ω y.1))) / (h : ℝ≥0∞) ^ 2 ≤
      ENNReal.ofReal (Real.sqrt (N * e / 2)) := by
  classical
  have : Nonempty (I → V) := nonempty_of_isProbabilityMeasure μ
  have : IsProbabilityMeasure (μ.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ρ.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hres (j : J) : Measurable (fun (ω : I → V) (y : B j) => ω y.1) :=
    Measurable.of_eval fun y => measurable_pi_apply y.1
  set κ : Kernel W (I → V) := condDistrib id F μ with hκdef
  have hκ : μ.map F ⊗ₘ κ = μ.map (fun ω => (F ω, ω)) :=
    compProd_map_condDistrib hF.aemeasurable aemeasurable_id
  have hμ : κ ∘ₘ μ.map F = μ :=
    (condDistrib_comp_map hF.aemeasurable aemeasurable_id).trans Measure.map_id
  let κj (j : J) : Kernel W (B j → V) := κ.map fun ω y => ω y.1
  let πj (j : J) : Kernel W (B j → V) := back.map fun ω y => ω y.1
  have hκj (j : J) : IsMarkovKernel (κj j) := Kernel.IsMarkovKernel.map _ (hres j)
  have hπj (j : J) : IsMarkovKernel (πj j) := Kernel.IsMarkovKernel.map _ (hres j)
  let d (j : J) (w : W) : ℝ≥0∞ := Bg.tv (κj j w) (πj j w)
  have hd (j : J) : Measurable (d j) := EntropyKernelPinsker.measurable_fibre_tv (κj j) (πj j)
  have hd1 (j : J) (w : W) : d j w ≤ 1 := CalEntropyTransfer.tv_le_one_of_prob _ _
  -- one colour
  have hcol (c : Fin N) : 2 * (∑ j : {j // col j = c}, ∫⁻ w, d j.1 w ^ 2 ∂μ.map F) ≤
      ENNReal.ofReal (e * (h : ℝ) ^ 2) := by
    set g : (I → V) → (∀ j : {j // col j = c}, B j.1 → V) := fun ω j y => ω y.1 with hgdef
    have hg : Measurable g := Measurable.of_eval fun j => hres j.1
    have : IsMarkovKernel (κ.map g) := Kernel.IsMarkovKernel.map _ hg
    have : IsMarkovKernel (back.map g) := Kernel.IsMarkovKernel.map _ hg
    have hη (w : W) : back.map g w = Measure.pi fun j : {j // col j = c} => πj j.1 w := by
      have hbl := map_pi_blocks (fun i => site i w) (fun j : {j // col j = c} => B j.1)
        (fun a b hab => hB a.1 b.1 (fun hh => hab (Subtype.ext hh)) (a.2.trans b.2.symm))
      rw [Kernel.map_apply _ hg, hprod, hgdef, hbl]
      refine congrArg Measure.pi (funext fun j => ?_)
      have h1 := map_pi_blocks (fun i => site i w) (fun _ : Unit => B j.1)
        (fun a b hab => (hab (Subsingleton.elim a b)).elim)
      have h2 := congrArg (Measure.map fun z : Unit → B j.1 → V => z ()) h1
      rw [Measure.map_map (measurable_pi_apply ()) (Measurable.of_eval fun _ => hres j.1),
        (measurePreserving_eval _ ()).map_eq] at h2
      change _ = πj j.1 w
      change _ = (back.map fun (ω : I → V) (y : B j.1) => ω y.1) w
      rw [Kernel.map_apply _ (hres j.1), hprod]
      exact h2.symm
    have hsq := EntropyWindowSquare.proof W {j // col j = c} (fun j => B j.1 → V)
      (μ.map F) (ρ.map F) (κ.map g) (back.map g) (fun j => πj j.1) hη
    have hmarg (j : {j // col j = c}) : (κ.map g).map (fun x => x j) = κj j.1 := by
      rw [← Kernel.map_comp_right κ hg (measurable_pi_apply j)]
      rfl
    simp only [hmarg] at hsq
    refine hsq.trans ?_
    have hpair : Measurable (fun ω : I → V => (F ω, ω)) := hF.prodMk measurable_id
    have hmap (ν : Measure (I → V)) [IsProbabilityMeasure ν] (ζ : Kernel W (I → V))
        [IsMarkovKernel ζ] (hζ : ν.map F ⊗ₘ ζ = ν.map (fun ω => (F ω, ω))) :
        ν.map F ⊗ₘ ζ.map g = ν.map (fun ω => (F ω, g ω)) := by
      rw [Measure.compProd_map hg, hζ, Measure.map_map (measurable_id.prodMap hg) hpair]
      rfl
    rw [hmap μ κ hκ, hmap ρ back hjoint]
    exact (klDiv_map_le μ ρ (hF.prodMk hg)).trans hkl
  have hall : 2 * (∑ j, ∫⁻ w, d j w ^ 2 ∂μ.map F) ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (e * (h : ℝ) ^ 2) := by
    rw [← Fintype.sum_fiberwise col, Finset.mul_sum]
    refine (Finset.sum_le_sum fun c _ => hcol c).trans_eq ?_
    simp
  have hcard : (Fintype.card J : ℝ≥0∞) ≤ (h : ℝ≥0∞) ^ 2 := by exact_mod_cast hJ
  have hmean := EntropyMeanWindowBound.proof W J (μ.map F) d h N
    (ENNReal.ofReal (e * (h : ℝ) ^ 2)) hh hcard (ENNReal.natCast_lt_top N)
    ENNReal.ofReal_lt_top hd hd1 hall
  have hone (j : J) : Bg.tv (μ.map (fun ω (y : B j) => ω y.1))
      ((back ∘ₘ μ.map F).map (fun ω (y : B j) => ω y.1)) ≤ ∫⁻ w, d j w ∂μ.map F := by
    have h1 : μ.map (fun ω (y : B j) => ω y.1) = κj j ∘ₘ μ.map F := by
      conv_lhs => rw [← hμ]
      exact Measure.map_comp _ _ (hres j)
    have h2 : (back ∘ₘ μ.map F).map (fun ω (y : B j) => ω y.1) = πj j ∘ₘ μ.map F :=
      Measure.map_comp _ _ (hres j)
    rw [h1, h2]
    exact (EntropyMixtureTV.proof W (B j → V) (μ.map F) (μ.map F) (κj j) (πj j)).1
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun j _ => hone j) _).trans
    (hmean.trans_eq ?_)
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have h1 : (N : ℝ≥0∞) * ENNReal.ofReal (e * (h : ℝ) ^ 2) / 2 =
      ENNReal.ofReal (N * e / 2 * (h : ℝ) ^ 2) := by
    rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos two_pos]
    congr 1
    ring
  have h2 : (0 : ℝ) ≤ N * e / 2 := by positivity
  rw [h1, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul h2, Real.sqrt_sq hh'.le, ← ENNReal.ofReal_natCast h,
    ← ENNReal.ofReal_div_of_pos hh', mul_div_cancel_right₀ _ hh'.ne']

end SigmaModel.TiltTerminalRestore
