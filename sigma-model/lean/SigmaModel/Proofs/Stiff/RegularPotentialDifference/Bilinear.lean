module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Directional bilinear jet bounds for RegularPotentialDifference (P2:L2683–2687). -/

public section

namespace SigmaModel.RegularPotentialDifference

open Filter
open scoped Topology

variable {P E F G : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem iteratedFDeriv_direction {f : P → E} {x : P} {m : ℕ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f x) (u : Fin (m + 1) → P) :
    iteratedFDeriv ℝ (m + 1) f x u =
      iteratedFDeriv ℝ m (fun p => fderiv ℝ f p (u (Fin.last m))) x (Fin.init u) := by
  rw [iteratedFDeriv_succ_apply_right]
  let L := ContinuousLinearMap.apply ℝ E (u (Fin.last m))
  have hfd : ContDiffAt ℝ m (fderiv ℝ f) x := hf.fderiv_right (by exact_mod_cast le_rfl)
  change L (iteratedFDeriv ℝ m (fun y => fderiv ℝ f y) x (Fin.init u)) =
    iteratedFDeriv ℝ m (L ∘ fderiv ℝ f) x (Fin.init u)
  rw [L.iteratedFDeriv_comp_left hfd le_rfl]
  rfl

private theorem direction_snoc {κ : Type*} {f : P → E} {x : P} {j : ℕ}
    (hf : ContDiffAt ℝ (j + 1 : ℕ) f x) (u : κ → P) (ρ : Fin j → κ) (i : κ) :
    iteratedFDeriv ℝ j (fun p => fderiv ℝ f p (u i)) x (u ∘ ρ) =
      iteratedFDeriv ℝ (j+1) f x (u ∘ Fin.snoc ρ i) := by
  rw [iteratedFDeriv_direction hf]
  simp only [Function.comp_apply, Fin.snoc_last]
  congr 1
  funext k
  simp [Fin.init]

private theorem direction_smooth {f : P → E} {x : P} {m : ℕ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f x) (v : P) :
    ContDiffAt ℝ m (fun p => fderiv ℝ f p v) x :=
  (ContinuousLinearMap.apply ℝ E v).contDiff.contDiffAt.comp x
    (hf.fderiv_right (by exact_mod_cast le_rfl))

/-- Subtuple bounds with a weight for each direction propagate through a bilinear map. -/
theorem norm_iteratedFDeriv_bilinear_weighted {κ : Type*} (B : E →L[ℝ] F →L[ℝ] G)
    {f : P → E} {g : P → F} {x : P} (u : κ → P) {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A C : ℝ} {m : ℕ} (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g x)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hfa : ∀ j ≤ m, ∀ σ : Fin j → κ,
      ‖iteratedFDeriv ℝ j f x (u ∘ σ)‖ ≤ A * ∏ i, w (σ i))
    (hgc : ∀ j ≤ m, ∀ σ : Fin j → κ,
      ‖iteratedFDeriv ℝ j g x (u ∘ σ)‖ ≤ C * ∏ i, w (σ i))
    (σ : Fin m → κ) :
    ‖iteratedFDeriv ℝ m (fun p => B (f p) (g p)) x (u ∘ σ)‖ ≤
      2^m * ‖B‖ * A * C * ∏ i, w (σ i) := by
  induction m generalizing f g A C with
  | zero =>
    simp only [iteratedFDeriv_zero_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      pow_zero, one_mul] at *
    have ha : ‖f x‖ ≤ A := by simpa using hfa 0 le_rfl σ
    have hc : ‖g x‖ ≤ C := by simpa using hgc 0 le_rfl σ
    exact (B.le_opNorm₂ _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left ha (norm_nonneg B)) hc
        (norm_nonneg _) (mul_nonneg (norm_nonneg B) hA))
  | succ m ih =>
    let v := u (σ (Fin.last m))
    let s := Fin.init σ
    let df := fun p => fderiv ℝ f p v
    let dg := fun p => fderiv ℝ g p v
    have ha' : ∀ j ≤ m, ∀ ρ : Fin j → κ,
        ‖iteratedFDeriv ℝ j df x (u ∘ ρ)‖ ≤ (A * w (σ (Fin.last m))) * ∏ i, w (ρ i) := by
      intro j hj ρ
      dsimp only [df, v]
      rw [direction_snoc (hf.of_le (by exact_mod_cast Nat.succ_le_succ hj))]
      convert hfa (j+1) (Nat.succ_le_succ hj) (Fin.snoc ρ (σ (Fin.last m))) using 1
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      ring
    have hc' : ∀ j ≤ m, ∀ ρ : Fin j → κ,
        ‖iteratedFDeriv ℝ j dg x (u ∘ ρ)‖ ≤ (C * w (σ (Fin.last m))) * ∏ i, w (ρ i) := by
      intro j hj ρ
      dsimp only [dg, v]
      rw [direction_snoc (hg.of_le (by exact_mod_cast Nat.succ_le_succ hj))]
      convert hgc (j+1) (Nat.succ_le_succ hj) (Fin.snoc ρ (σ (Fin.last m))) using 1
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      ring
    have hfm : ContDiffAt ℝ m f x := hf.of_le (by exact_mod_cast m.le_succ)
    have hgm : ContDiffAt ℝ m g x := hg.of_le (by exact_mod_cast m.le_succ)
    have hdf := direction_smooth hf v
    have hdg := direction_smooth hg v
    have hde : (fun p => fderiv ℝ (fun y => B (f y) (g y)) p v) =ᶠ[𝓝 x]
        (fun p => B (f p) (dg p)) + (fun p => B (df p) (g p)) := by
      filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with p hp hq
      rw [B.fderiv_of_bilinear (hp.differentiableAt (by simp))
        (hq.differentiableAt (by simp))]
      rfl
    have hB {f : P → E} {g : P → F} {k : ℕ}
        (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
        ContDiffAt ℝ k (fun p => B (f p) (g p)) x :=
      (B.contDiff.contDiffAt.comp x hf).clm_apply hg
    have hinit : Fin.init (u ∘ σ) = u ∘ s := rfl
    rw [iteratedFDeriv_direction (hB hf hg), hinit]
    change ‖iteratedFDeriv ℝ m (fun p => fderiv ℝ (fun p => B (f p) (g p)) p v) x (u ∘ s)‖ ≤ _
    rw [(hde.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_add_apply (hB hfm hdg)
      (hB hdf hgm)]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add
      (ih hfm hdg hA (mul_nonneg hC (hw _)) (fun j hj => hfa j (hj.trans m.le_succ)) hc' s)
      (ih hdf hgm (mul_nonneg hA (hw _)) hC ha'
        (fun j hj => hgc j (hj.trans m.le_succ)) s)).trans ?_
    rw [Fin.prod_univ_castSucc]
    change _ ≤ 2^(m+1) * ‖B‖ * A * C * ((∏ i, w (s i)) * w (σ (Fin.last m)))
    ring_nf
    exact le_rfl

end SigmaModel.RegularPotentialDifference

