module

public import SigmaModel.Proofs.Stable.Cumulants.Sources
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Mixed derivatives of a two-field log transform

Conversion from scalar mixed derivatives to labelled Fréchet derivatives in L6542–L6545.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace SigmaModel.RotorCumulantSources

private def prepend {E : Type*} {l : ℕ} (v : Fin l → E) (e : E) (k : ℕ) :
    Fin (l + k) → E :=
  fun i => if h : i.val < k then e else v ⟨i.val - k, by omega⟩

private theorem prepend_succ {E : Type*} {l : ℕ} (v : Fin l → E) (e : E) (k : ℕ) :
    prepend v e (k + 1) = Fin.cons e (prepend v e k) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [prepend]
  · have h : j.val + 1 < k + 1 ↔ j.val < k := by omega
    simp only [prepend, Fin.cons_succ, Fin.val_succ]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (h.mp h1)).elim
    · exact (h1 (h.mpr h2)).elim
    · congr 1
      apply Fin.ext
      change j.val + 1 - (k + 1) = j.val - k
      omega

private theorem iteratedDeriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E → ℂ) (x e : E) {l : ℕ} (v : Fin l → E) (k : ℕ) (z : ℂ)
    (hs : ContDiffAt ℂ (↑(l + k) : WithTop ENat) F (x + z • e)) :
    iteratedDeriv k (fun t => iteratedFDeriv ℂ l F (x + t • e) v) z =
      iteratedFDeriv ℂ (l + k) F (x + z • e) (prepend v e k) := by
  induction k generalizing z with
  | zero =>
    rw [iteratedDeriv_zero, show prepend v e 0 = v from funext fun i => dite_eq_right (by omega)]
    rfl
  | succ k ih =>
    have hline (t : ℂ) : HasDerivAt (fun s : ℂ => x + s • e) e t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).const_add x
    have hsmall : ContDiffAt ℂ (↑(l + k) : WithTop ENat) F (x + z • e) :=
      hs.of_le (by exact_mod_cast Nat.le_succ (l + k))
    have heq : (fun t => iteratedDeriv k (fun s => iteratedFDeriv ℂ l F (x + s • e) v) t)
        =ᶠ[𝓝 z] fun t => iteratedFDeriv ℂ (l + k) F (x + t • e) (prepend v e k) := by
      filter_upwards [(hline z).continuousAt.eventually (hsmall.eventually (by
          exact fun h => ENat.natCast_ne_top _ (WithTop.coe_injective h)))]
        with t ht
      exact ih t ht
    have hd : DifferentiableAt ℂ (iteratedFDeriv ℂ (l + k) F) (x + z • e) :=
      (hs.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt (by simp)
    have hder := (hd.continuousMultilinear_apply_const (prepend v e k)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq z (hline z) rfl
    rw [iteratedDeriv_succ, heq.deriv_eq,
      show deriv (fun t => iteratedFDeriv ℂ (l + k) F (x + t • e) (prepend v e k)) z = _ from
        hder.deriv, prepend_succ]
    exact (hd.iteratedFDeriv_succ_apply_left' (m := Fin.cons e (prepend v e k))).symm

/-- Mixed scalar partial derivatives use the same directions as the full Fréchet derivative. -/
theorem mixed_partial_eq_fderiv (F : (Fin 2 → ℂ) → ℂ) (k l : ℕ)
    (hF : ContDiffAt ℂ (↑(l + k) : WithTop ENat) F 0) :
    rotorMixedAtZero (fun z w => F (z • Pi.single 0 1 + w • Pi.single 1 1)) k l =
      iteratedFDeriv ℂ (l + k) F 0
        (fun i => Pi.single (if i.val < k then 0 else 1) 1) := by
  let u : Fin 2 → ℂ := Pi.single 0 1
  let v : Fin 2 → ℂ := Pi.single 1 1
  have hu : Continuous (fun z : ℂ => z • u) := by fun_prop
  have hFl : ContDiffAt ℂ (↑l : WithTop ENat) F 0 :=
    hF.of_le (by exact_mod_cast Nat.le_add_right l k)
  have hinner : (fun z : ℂ => iteratedDeriv l (fun w : ℂ => F (z • u + w • v)) 0) =ᶠ[𝓝 0]
      fun z => iteratedFDeriv ℂ l F (z • u) (fun _ => v) := by
    have hnear : ∀ᶠ z : ℂ in 𝓝 0, ContDiffAt ℂ (↑l : WithTop ENat) F (z • u) := by
      apply hu.continuousAt.eventually
      simpa only [zero_smul] using hFl.eventually (by
          exact fun h => ENat.natCast_ne_top _ (WithTop.coe_injective h))
    filter_upwards [hnear] with z hz
    have hl := iteratedDeriv_line F (z • u) v (Fin.elim0 : Fin 0 → Fin 2 → ℂ) l 0
      (by simpa only [Nat.zero_add, zero_smul, add_zero] using hz)
    calc
      _ = iteratedFDeriv ℂ (0 + l) F (z • u) (fun _ => v) := by
        simpa only [iteratedFDeriv_zero_apply, zero_smul, add_zero,
          show prepend (Fin.elim0 : Fin 0 → Fin 2 → ℂ) v l = fun _ => v from
            funext (fun i => dite_eq_left (by simpa only [Nat.zero_add] using i.isLt))] using hl
      _ = _ := congrArg (fun n => iteratedFDeriv ℂ n F (z • u) (fun _ => v)) (Nat.zero_add l)
  unfold rotorMixedAtZero
  change iteratedDeriv k (fun z => iteratedDeriv l (fun w : ℂ => F (z • u + w • v)) 0) 0 = _
  rw [(hinner.iteratedDeriv k).eq_of_nhds]
  have hout := iteratedDeriv_line F (0 : Fin 2 → ℂ) u (fun _ : Fin l => v) k 0
    (by simpa only [zero_smul, add_zero] using hF)
  simp only [zero_add, zero_smul] at hout
  rw [hout]
  congr 1
  funext i
  by_cases hi : i.val < k <;> simp [prepend, hi, u, v]


/-- The mixed logarithmic derivative of the two-field transform is the repeated cumulant. -/
theorem mixed_partial_eq_cumulant
    (hder : Bg.JointCumulantDerivative.Stmt.{0,0})
    {V : Type} [Fintype V] {d : ℕ} (g : SpinGraph V) (A B : Finset V)
    (v : V × Fin (d + 1) → ℝ) (k l : ℕ) (hkl : 0 < k + l) :
    rotorMixedAtZero (fun z w => Complex.log (g.twoField A B v z w)) k l =
      Bg.jointCumulant (g.law (d + 1))
        (Fin.addCases (fun _ : Fin k => rotorDirectionalSource A v)
          (fun _ : Fin l => rotorDirectionalSource B v)) := by
  let X : Fin 2 → Config V (d + 1) → ℂ := ![rotorDirectionalSource A v, rotorDirectionalSource B v]
  have hX (j : Fin 2) : Continuous (X j) := by
    fin_cases j
    · exact continuous_directionalSource A v
    · exact continuous_directionalSource B v
  let _ : CompactSpace (Sph (d + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hbounded (j : Fin 2) : ∃ M : ℝ, ∀ q, ‖X j q‖ ≤ M := by
    have hcomp := (isCompact_univ.image (hX j).norm).bddAbove
    obtain ⟨M, hM⟩ := hcomp
    exact ⟨M, fun q => hM ⟨q, Set.mem_univ _, rfl⟩⟩
  choose M hM using hbounded
  let bound := max 0 (max (M 0) (M 1))
  have hb (j : Fin 2) (q : Config V (d + 1)) : ‖X j q‖ ≤ bound := by
    apply (hM j q).trans
    fin_cases j
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  let _ := g.isProbabilityMeasure_law (Nat.succ_pos d)
  obtain ⟨r, hr, h⟩ := hder 2 bound (le_max_left _ _)
  obtain ⟨_, _, hs, hD⟩ := h (g.law (d + 1)) X (by simp) (fun j => (hX j).measurable) hb
  let F := fun t : Fin 2 → ℂ => Complex.log (∫ q,
    Complex.exp (∑ j, t j * X j q) ∂g.law (d + 1))
  have hF : ContDiffAt ℂ (↑(l + k) : WithTop ENat) F 0 :=
    ((hs 0 (Metric.mem_ball_self hr)).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).of_le (by simp)
  have hfield (z w : ℂ) :
      F (z • Pi.single 0 1 + w • Pi.single 1 1) = Complex.log (g.twoField A B v z w) := by
    simp [F, SpinGraph.twoField, Fin.sum_univ_two, X]
  let labels (i : Fin (l + k)) : Fin 2 := if i.val < k then 0 else 1
  rw [← show (fun z w => F (z • Pi.single 0 1 + w • Pi.single 1 1)) =
    (fun z w => Complex.log (g.twoField A B v z w)) from funext fun z => funext (hfield z)]
  rw [mixed_partial_eq_fderiv F k l hF]
  change iteratedFDeriv ℂ (l + k) F 0 (fun i => Pi.single (labels i) 1) = _
  rw [hD (l + k) labels (by omega)]
  let e : Fin (k + l) ≃ Fin (l + k) := finCongr (Nat.add_comm k l)
  rw [← jointCumulant_reindex (g.law (d + 1)) (fun i => X (labels i)) e]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hj : (e (Fin.castAdd l j)).val < k := j.isLt
    simp [labels, hj, X]
  · have hj : ¬ (e (Fin.natAdd k j)).val < k := by
      change ¬ k + j.val < k
      omega
    simp [labels, hj, X]

end SigmaModel.RotorCumulantSources
