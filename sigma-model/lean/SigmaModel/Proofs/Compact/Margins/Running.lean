module

public import SigmaModel.Proofs.Compact.Margins.Grid
public import SigmaModel.Proofs.Compact.Margins.Distance
public import SigmaModel.Proofs.Mass.MeanChord.Geometry

/-! Running block means and outgoing chart, P2:L1162–1164. -/

public section

namespace SigmaModel
open Compact CompactMargins

private theorem mean_near_spin {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L)
    {φ : ℝ → ℝ} (hφ : IsBump φ) {n : ℕ} (q : Config g.X n)
    {u : ℝ} (hu : 0 ≤ u) (h : ∀ e, chord q e ≤ u) (x : g.X) :
    ‖g.mean φ q (g.index x) - (q x : Amb n)‖ ≤ 2 * g.L * u := by
  apply mean_sub_le hg hL hφ
  intro y hy
  have hd := block_diameter g hg hy
  calc
    _ ≤ (siteDist y x : ℝ) * u := chord_path q h y x
    _ ≤ _ := by gcongr; exact_mod_cast hd

theorem CompactRunningMeans.proof : CompactRunningMeans.Stmt := by
  intro φ hφ
  refine ⟨10, by norm_num, ?_⟩
  intro d hd g hg hL hsmall n _ q V hE
  have hτ : d.τ < 1 := hd.2.2.2.2.2.1
  have hν : 0 < d.ν₀ := hd.2.2.2.2.2.2.1
  have hT : 0 < d.T := hd.2.2.2.2.2.2.2.1
  let u := (8 * d.T) ^ (1 / p)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hc : ∀ e, chord q e ≤ u :=
    chord_le_of_Ecut q d.rate (hE.trans (by linarith))
  have hnear := mean_near_spin hg hL hφ q hu hc
  have hhat (x : g.X) : ‖hat (g.mean φ q (g.index x)) - (q x : Amb n)‖ ≤
      4 * g.L * u := by
    unfold hat
    have h := norm_normalized_sub_le (g.mean φ q (g.index x)) (q x : Amb n)
      (by simp)
    linarith [hnear x]
  change 4 * d.ν₀ + 10 * g.L * u < d.τ / 4 at hsmall
  have hLu : 0 ≤ (g.L : ℝ) * u := by positivity
  constructor
  · intro Y
    obtain ⟨f, hf, _⟩ := block_cross g hg (Y, 0)
    have h := hnear f.1
    rw [hf] at h
    have hh := norm_sub_norm_le (q f.1 : Amb n) (g.mean φ q Y)
    rw [norm_sub_rev] at hh
    have hn : ‖(q f.1 : Amb n)‖ = 1 := by simp
    linarith
  · intro hnoise e
    obtain ⟨f, hf, hf'⟩ := block_cross g hg e
    have h₁ := hhat f.1
    have h₂ := hhat f.tip
    rw [hf] at h₁
    rw [hf'] at h₂
    have h₃ := hc f
    have h₄ := hnoise e.1
    have h₅ := hnoise e.tip
    unfold Grid.noiseChord at h₄ h₅
    unfold chord at h₃ ⊢
    have ht : ‖(V e.1 : Amb n) - (V e.tip : Amb n)‖ ≤
        ‖(V e.1 : Amb n) - hat (g.mean φ q e.1)‖ +
        ‖hat (g.mean φ q e.1) - (q f.1 : Amb n)‖ +
        ‖(q f.1 : Amb n) - (q f.tip : Amb n)‖ +
        ‖hat (g.mean φ q e.tip) - (q f.tip : Amb n)‖ +
        ‖(V e.tip : Amb n) - hat (g.mean φ q e.tip)‖ := by
      calc
        _ ≤ ‖(V e.1 : Amb n) - hat (g.mean φ q e.1)‖ +
            ‖hat (g.mean φ q e.1) - (V e.tip : Amb n)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := by
          have hₐ := norm_sub_le_norm_sub_add_norm_sub
            (hat (g.mean φ q e.1)) (q f.1 : Amb n) (V e.tip : Amb n)
          have h_b := norm_sub_le_norm_sub_add_norm_sub
            (q f.1 : Amb n) (q f.tip : Amb n) (V e.tip : Amb n)
          have h_c := norm_sub_le_norm_sub_add_norm_sub
            (q f.tip : Amb n) (hat (g.mean φ q e.tip)) (V e.tip : Amb n)
          rw [norm_sub_rev (q f.tip : Amb n) (hat (g.mean φ q e.tip)),
            norm_sub_rev (hat (g.mean φ q e.tip)) (V e.tip : Amb n)] at h_c
          linarith
    have hL' : (1 : ℝ) ≤ g.L := by exact_mod_cast (show 1 ≤ g.L by omega)
    have hmul := mul_le_mul_of_nonneg_right hL' hu
    linarith

end SigmaModel
