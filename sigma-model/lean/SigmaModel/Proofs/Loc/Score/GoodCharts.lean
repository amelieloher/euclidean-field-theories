module

public import SigmaModel.Proofs.Loc.Score.GoodGeometry
public import SigmaModel.Proofs.Loc.Score.Chart

/-! Geometry of the positive chart on the short-chord event of `LocChordScore`, L3044. -/

public section

namespace SigmaModel.LocScore

open Bg

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {n : ℕ}

theorem inner_ge_of_chord (e q : Sph n) (h : ‖(q : Amb n) - e‖ ≤ 1) :
    1 / 2 ≤ inner ℝ (e : Amb n) q := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, norm_sub_sq_real, spinNorm, spinNorm,
    real_inner_comm] at h
  linarith

theorem chartCoord_le_chord (b : ℝ) (e q : Sph n) :
    ‖chartCoord b e q‖ ≤ Real.sqrt b * ‖(q : Amb n) - e‖ := by
  have h : spinProj e ((q : Amb n) - (e : Amb n)) = spinProj e (q : Amb n) := by
    simp only [spinProj, inner_sub_right, spinInner, sub_smul, one_smul]
    abel
  rw [chartCoord, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← h]
  exact mul_le_mul_of_nonneg_left (spinProj_norm e _) (Real.sqrt_nonneg _)

theorem mean_near_parent (T : Periods G) (U : Periods H) (φ : ℝ → ℝ) (L : ℕ)
    {A : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular A)
    (hT : T.IsCoarse (ordinaryGrid φ L) U)
    (q : Config G n) (x j : G) {τ : ℝ} (hτ : 0 ≤ τ) {r : ℕ}
    (h : ∀ e : EdgeOf G, T.graphDist x e.1 ≤ r → ‖T.diff q e‖ ≤ τ)
    (hj : T.graphDist x j + 2 * L ≤ r) :
    let g := ordinaryGrid φ L
    let m := g.mean (fun k => (q (T.siteOf g U (T.blockOf g U j) k) : Amb n))
    ‖m - (q j : Amb n)‖ ≤ (2 * L : ℕ) * τ := by
  intro g m
  apply blockMean_distance_bound (ordinaryGrid φ L) hg
  intro k hk
  have hd : T.graphDist j (T.siteOf g U (T.blockOf g U j) k) ≤ 2 * L :=
    blockSite_near T U φ hg hT j hk
  refine (chord_of_shortBonds T q h (by omega : T.graphDist x j +
    T.graphDist j (T.siteOf g U (T.blockOf g U j) k) ≤ r)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hτ

theorem normalize_near_spin (m : Amb n) (q : Sph n) {η : ℝ} (h : ‖m - (q : Amb n)‖ ≤ η)
    (hr : 0 < ‖m‖) : ‖‖m‖⁻¹ • m - (q : Amb n)‖ ≤ 2 * η := by
  have he : ‖‖m‖⁻¹ • m - m‖ = |1 - ‖m‖| := by
    rw [show ‖m‖⁻¹ • m - m = (‖m‖⁻¹ - 1) • m by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    calc
      _ = |(‖m‖⁻¹ - 1) * ‖m‖| := by rw [abs_mul, abs_of_pos hr]
      _ = _ := by congr 1; field_simp [hr.ne']
  rw [show ‖m‖⁻¹ • m - (q : Amb n) =
    (‖m‖⁻¹ • m - m) + (m - (q : Amb n)) by abel]
  refine (norm_add_le _ _).trans ?_
  rw [he, abs_sub_comm]
  have hu := abs_norm_sub_norm_le m (q : Amb n)
  rw [spinNorm q] at hu
  linarith

theorem charts_of_shortBonds (T : Periods G) (U : Periods H) (φ : ℝ → ℝ) (L : ℕ)
    {A : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular A)
    (hT : T.IsCoarse (ordinaryGrid φ L) U)
    (q : Config G n) (V : Config H n) (x : G) {b b' τ r ρ : ℝ}
    (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ) (hr : ρ + 2 * L ≤ r)
    (heps : (r + 2 * (4 * L + 1)) * τ ≤ 1)
    (hbond : ∀ e : EdgeOf G, (T.graphDist x e.1 : ℝ) ≤ r → ‖T.diff q e‖ ≤ τ)
    (hout : ∀ j, (T.graphDist x j : ℝ) ≤ ρ →
      let g := ordinaryGrid φ L
      let m := g.mean (fun k => (q (T.siteOf g U (T.blockOf g U j) k) : Amb n))
      ‖(V (T.blockOf g U j) : Amb n) - ‖m‖⁻¹ • m‖ ≤ τ)
    (hsmall : (2 * L : ℝ) * τ < 1 / 4) :
    let g := ordinaryGrid φ L
    let e := V (T.blockOf g U x)
    (∀ j, (T.graphDist x j : ℝ) ≤ r →
      1 / 2 ≤ inner ℝ (e : Amb n) (q j : Amb n) ∧
      ‖chartCoord b e (q j)‖ ≤ Real.sqrt b * ((r + (4 * L + 1)) * τ)) ∧
    ∀ j, (T.graphDist x j : ℝ) ≤ ρ →
      let v := V (T.blockOf g U j)
      1 / 2 ≤ inner ℝ (e : Amb n) (v : Amb n) ∧
      ‖chartCoord b' e v‖ ≤ Real.sqrt b' * ((r + 2 * (4 * L + 1)) * τ) := by
  intro g e
  have hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hbond' (a : EdgeOf G) (ha : T.graphDist x a.1 ≤ ⌊r⌋₊) : ‖T.diff q a‖ ≤ τ :=
    hbond a ((Nat.le_floor_iff hr0).mp ha)
  have hx (j : G) (hj : (T.graphDist x j : ℝ) ≤ r) :
      ‖(q j : Amb n) - q x‖ ≤ r * τ := by
    have h : T.graphDist x x + T.graphDist x j ≤ ⌊r⌋₊ := by
      rw [ObsLoads.graphDist_self, zero_add, Nat.le_floor_iff hr0]
      exact hj
    exact (chord_of_shortBonds T q hbond' h).trans (mul_le_mul_of_nonneg_right hj hτ)
  have hout' (j : G) (hj : (T.graphDist x j : ℝ) ≤ ρ) :
      ‖(V (T.blockOf g U j) : Amb n) - q j‖ ≤ (4 * L + 1) * τ := by
    let m := g.mean (fun k => (q (T.siteOf g U (T.blockOf g U j) k) : Amb n))
    have hj' : T.graphDist x j + 2 * L ≤ ⌊r⌋₊ := by
      rw [Nat.le_floor_iff hr0]
      push_cast
      linarith
    have hm := mean_near_parent T U φ L hg hT q x j hτ hbond' hj'
    change ‖m - (q j : Amb n)‖ ≤ _ at hm
    push_cast at hm
    have hm0 : 0 < ‖m‖ := by
      have hnorm := abs_norm_sub_norm_le m (q j : Amb n)
      rw [spinNorm] at hnorm
      have haux := (neg_abs_le (‖m‖ - 1)).trans (le_refl _)
      linarith
    have hd := normalize_near_spin m (q j) hm hm0
    have ht := hout j hj
    change ‖(V (T.blockOf g U j) : Amb n) - ‖m‖⁻¹ • m‖ ≤ τ at ht
    rw [show (V (T.blockOf g U j) : Amb n) - (q j : Amb n) =
      ((V (T.blockOf g U j) : Amb n) - ‖m‖⁻¹ • m) + (‖m‖⁻¹ • m - (q j : Amb n)) by abel]
    exact (norm_add_le _ _).trans ((add_le_add ht hd).trans_eq (by ring))
  have he₀ : ‖(q x : Amb n) - e‖ ≤ (4 * L + 1) * τ := by
    rw [norm_sub_rev]
    exact hout' x (by simpa [ObsLoads.graphDist_self] using hρ)
  have hqe (j : G) (hj : (T.graphDist x j : ℝ) ≤ r) :
      ‖(q j : Amb n) - e‖ ≤ (r + (4 * L + 1)) * τ := by
    rw [show (q j : Amb n) - (e : Amb n) =
      ((q j : Amb n) - (q x : Amb n)) + ((q x : Amb n) - (e : Amb n)) by abel]
    exact (norm_add_le _ _).trans ((add_le_add (hx j hj) he₀).trans_eq (by ring))
  constructor
  · intro j hj
    have h := hqe j hj
    have hε : (r + (4 * L + 1)) * τ ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hτ) heps
      linarith [Nat.cast_nonneg (α := ℝ) L]
    exact ⟨inner_ge_of_chord e (q j) (h.trans hε), (chartCoord_le_chord b e (q j)).trans
      (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))⟩
  · intro j hj v
    have hj' : (T.graphDist x j : ℝ) ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) L]
    have h : ‖(v : Amb n) - e‖ ≤ (r + 2 * (4 * L + 1)) * τ := by
      rw [show (v : Amb n) - (e : Amb n) =
        ((v : Amb n) - (q j : Amb n)) + ((q j : Amb n) - (e : Amb n)) by abel]
      exact (norm_add_le _ _).trans ((add_le_add (hout' j hj) (hqe j hj')).trans_eq (by ring))
    exact ⟨inner_ge_of_chord e v (h.trans heps), (chartCoord_le_chord b' e v).trans
      (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))⟩

end SigmaModel.LocScore
