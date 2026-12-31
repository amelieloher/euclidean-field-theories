module

public import SigmaModel.Proofs.Step.Orbit.FixedChart
public import SigmaModel.Proofs.Step.Orbit.GeometricPath
public import SigmaModel.Proofs.Exp.TransferBound.Transport
public import SigmaModel.Proofs.Tools.JetLe.Basic
public import SigmaModel.Defs.Step.Over

/-! Dimension-independent fixed-pole graph-chart jets of the old term at any interior
coordinate (L1818, L1859–L1862). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore MovedLongAux
open scoped Matrix

open Classical in
@[expose] noncomputable def anchoredChart {G : Type} {n : ℕ} (I : Finset G)
    (e : Sph n) (w : G → ℝ) (z : I → Amb n) : Config G n := fun y =>
  if hy : y ∈ I then chartSpin e (w y • tang (e : Amb n) (z ⟨y, hy⟩)) else e

theorem anchored_chart_budget (n r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G 𝕜 : Type} [AddCommGroup G] [RCLike 𝕜]
      (T : Periods G) (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
      (f : Config G n → 𝕜) (e : Sph n) (u N : ℝ),
      0 < u → T.IsTermAt r u x Q E f N →
      let I := T.sites E
      let w := fun y => min 1 (u * (1 + (T.graphDist y x : ℝ)) ^ 8)
      ∀ z : I → Amb n,
      (∀ i : I, ‖w i • tang (e : Amb n) (z i)‖ ≤ 1 / 2) →
      (∀ b ∈ E, ‖T.diff (anchoredChart I e w z) b‖ < 4 * u) →
      LiftFlatScore.JetAt r (fun z => f (anchoredChart I e w z)) z (C * N) := by
  classical
  obtain ⟨B, hB, hgraph⟩ := fixed_graph_chart n r
  obtain ⟨C, hC, hpath⟩ := local_path_budget r
  refine ⟨C * B ^ r, by positivity, ?_⟩
  intro G 𝕜 _ _ T x Q E f e u N hu hf I w z hz hdom
  let q := anchoredChart I e w
  have hw (y : G) : 0 < w y ∧ w y ≤ 1 := ⟨lt_min zero_lt_one (by positivity),
    min_le_left _ _⟩
  have hN : 0 ≤ N := (norm_nonneg _).trans (Tools.jetLe_value hf.bound.2 hu (q z) hdom)
  have hq (i : G) (hi : i ∈ I) :
      ContDiffAt ℝ r (fun t => (q t i : Amb n)) z ∧
      ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun t => (q t i : Amb n)) z‖ ≤ B * w i ^ j := by
    let L : (I → Amb n) →L[ℝ] Amb n :=
      w i • (tangL (e : Amb n)).comp (ContinuousLinearMap.proj ⟨i, hi⟩)
    have hL (t : I → Amb n) : L t = w i • tang (e : Amb n) (t ⟨i, hi⟩) := rfl
    have hnorm : ‖L‖ ≤ w i := by
      apply ContinuousLinearMap.opNorm_le_bound L (hw i).1.le
      intro t
      rw [hL, norm_smul, Real.norm_eq_abs, abs_of_pos (hw i).1]
      exact mul_le_mul_of_nonneg_left
        ((DensityTransferBound.tang_norm_le e _).trans (norm_le_pi_norm t ⟨i, hi⟩)) (hw i).1.le
    have htan (t : I → Amb n) : inner ℝ (e : Amb n) (L t) = 0 := by
      rw [hL]
      simp [tang, inner_smul_right, inner_sub_right]
    have h := hgraph e L z htan (by rw [hL]; exact hz ⟨i, hi⟩)
    have heq : (fun t => (q t i : Amb n)) = fun t => (chartSpin e (L t) : Amb n) := by
      funext t
      simp [q, anchoredChart, hi, hL]
    rw [heq]
    exact ⟨h.1, fun j hj => (h.2 j hj).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (zero_le_one.trans hB))⟩
  refine hpath I w q z f N B hN hB hw hf.isLocal (hf.bound.1 (q z) hdom) ?_
    (fun i hi => (hq i hi).1) (fun i hi j hj hjp => ((hq i hi).2 j hj).trans ?_)
  · obtain ⟨b, hb, hbound⟩ := hf.bound.2
    intro m hm A hA
    have h' := hbound m hm (q z) hdom A (fun j y v =>
      (hA j y v).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)))
    have hn (k : ℕ) (hk : k ∈ Finset.range (r + 1)) : 0 ≤ b k :=
      Tools.jetLe_coeff_nonneg hu.le (q z) hdom b hbound k (by simpa using hk)
    exact h'.trans ((Finset.single_le_sum hn (Finset.mem_range.mpr (by omega))).trans hb)
  · exact mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_of_le_one (hw i).1.le (hw i).2 hjp) (zero_le_one.trans hB)

end SigmaModel.Orbit
