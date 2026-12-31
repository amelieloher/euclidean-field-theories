module

public import SigmaModel.Statements.Lift.SquareMatrices
import SigmaModel.Proofs.Lift.BandFine.Folding
import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import Mathlib.Tactic.FieldSimp

/-!
# Fine cell bands for prediction gradients

Proves `LiftBandFineMatrices`, e.lift.bands, L4207–L4211, from the gradient
row estimates and preservation of cancellation under one prediction.
-/

public section

open scoped Matrix

namespace SigmaModel
namespace LiftBandFine

noncomputable section

open Finset

private def avg {I : Type} (s : Finset I) (f : I → ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x

private theorem avg_const {I : Type} {s : Finset I} (hs : s.Nonempty) (r : ℝ) :
    avg s (fun _ => r) = r := by
  have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [avg, sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

private theorem avg_sub {I : Type} (s : Finset I) (f q : I → ℝ) :
    avg s (fun x => f x - q x) = avg s f - avg s q := by
  rw [avg, sum_sub_distrib, mul_sub, avg, avg]

private theorem abs_avg_le {I : Type} {s : Finset I} (hs : s.Nonempty) {f : I → ℝ} {d : ℝ}
    (hf : ∀ x ∈ s, |f x| ≤ d) : |avg s f| ≤ d := by
  rw [avg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s.card : ℝ)⁻¹)]
  calc
    _ ≤ (s.card : ℝ)⁻¹ * ∑ x ∈ s, |f x| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ avg s (fun _ => d) := mul_le_mul_of_nonneg_left (sum_le_sum hf) (by positivity)
    _ = d := avg_const hs d

private theorem abs_avg_sub_le {I : Type} {s t : Finset I} (hs : s.Nonempty)
    (ht : t.Nonempty) {f : I → ℝ} {d : ℝ} (hf : ∀ x ∈ s, ∀ y ∈ t, |f x - f y| ≤ d) :
    |avg s f - avg t f| ≤ d := by
  have he : avg s (fun x => avg t (fun y => f x - f y)) = avg s f - avg t f := by
    conv_lhs =>
      arg 2
      ext x
      rw [avg_sub, avg_const ht]
    rw [avg_sub, avg_const hs]
  rw [← he]
  exact abs_avg_le hs fun x hx => abs_avg_le ht (hf x hx)

variable {φ : ℝ → ℝ} {L : ℕ} {X : TorusChain} {n : ℕ}
  {A : ℕ → ℝ} {F : FormClass} {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ}

local notation "grid" => (fun _ : ℕ => ordinaryGrid φ L)

private def cell (i m : ℕ) (x : X.Grp i) : Finset (X.Grp i) := by
  classical
  exact univ.filter fun y => X.liftAncestor grid i m y = X.liftAncestor grid i m x

private theorem mem_cell (i m : ℕ) (x y : X.Grp i) :
    y ∈ cell (φ := φ) (L := L) (X := X) i m x ↔
      X.liftAncestor grid i m y = X.liftAncestor grid i m x := by
  classical
  simp [cell]

private theorem cell_nonempty (i m : ℕ) (x : X.Grp i) :
    (cell (φ := φ) (L := L) (X := X) i m x).Nonempty :=
  ⟨x, (mem_cell i m x x).mpr rfl⟩

private theorem cell_nested (hL : 0 < L) (hX : X.IsCompatible grid n)
    {i h j : ℕ} (hh : h ≤ j) (hj : i + j ≤ n) {x y : X.Grp i}
    (hy : y ∈ cell (φ := φ) (L := L) (X := X) i h x) :
    y ∈ cell (φ := φ) (L := L) (X := X) i j x := by
  obtain ⟨z, hz, he⟩ := cell_lift hL hX i h (by omega) (x := y)
    (a := ancestor grid i ((X.per i).lift x) h) ((mem_cell i h x y).mp hy)
  apply (mem_cell i j x y).mpr
  rw [← hz, ancestor_project hL hX i j hj]
  unfold TorusChain.liftAncestor
  congr 1
  rw [show j = h + (j - h) by omega, ancestor_add, ancestor_add, he]

private def avgMatrix (i m : ℕ) : Matrix (EdgeOf (X.Grp i)) (EdgeOf (X.Grp i)) ℝ := by
  classical
  exact Matrix.of fun e f => if e.2 = f.2 ∧
      X.liftAncestor grid i m e.1 = X.liftAncestor grid i m f.1 then
    ((cell (φ := φ) (L := L) (X := X) i m e.1).card : ℝ)⁻¹ else 0

private theorem avgMatrix_mul {J : Type} (i m : ℕ)
    (K : Matrix (EdgeOf (X.Grp i)) J ℝ) (x : X.Grp i) (μ : Fin 2) (y : J) :
    (avgMatrix (φ := φ) (L := L) (X := X) i m * K) (x, μ) y =
      avg (cell (φ := φ) (L := L) (X := X) i m x) (fun z => K (z, μ) y) := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [avgMatrix, Matrix.of_apply, ite_mul, zero_mul]
  have hs (z : X.Grp i) :
      (∑ v : Fin 2, if μ = v ∧ X.liftAncestor grid i m x = X.liftAncestor grid i m z
        then ((cell (φ := φ) (L := L) (X := X) i m x).card : ℝ)⁻¹ * K (z, v) y
        else 0) =
      if z ∈ cell (φ := φ) (L := L) (X := X) i m x then
        ((cell (φ := φ) (L := L) (X := X) i m x).card : ℝ)⁻¹ * K (z, μ) y else 0 := by
    by_cases hz : X.liftAncestor (fun _ => ordinaryGrid φ L) i m z =
        X.liftAncestor (fun _ => ordinaryGrid φ L) i m x
    · simp [mem_cell, hz]
    · simp [mem_cell, hz, Ne.symm hz]
  simp only [hs]
  rw [avg, mul_sum]
  unfold cell
  rw [sum_filter]
  simp only [mem_filter, mem_univ, true_and]

private theorem band_apply {J : Type} {i k h : ℕ} (hh : h < k)
    (K : Matrix (EdgeOf (X.Grp i)) J ℝ) (x : X.Grp i) (μ : Fin 2) (y : J) :
    (X.liftBand grid i k h * K) (x, μ) y =
      avg (cell (φ := φ) (L := L) (X := X) i h x) (fun z => K (z, μ) y) -
        avg (cell (φ := φ) (L := L) (X := X) i (h + 1) x) (fun z => K (z, μ) y) := by
  classical
  let M := avgMatrix (φ := φ) (L := L) (X := X) i
  change ((if h < k then M h - M (h + 1) else M h) * K :
    Matrix (EdgeOf (X.Grp i)) J ℝ) (x, μ) y = _
  rw [ite_eq_left hh, Matrix.sub_mul, Matrix.sub_apply]
  simp only [M, avgMatrix_mul]

private theorem pair_entry (hL : 0 < L) (hX : X.IsCompatible grid n)
    (hg : (ordinaryGrid φ L).IsRegular A) (hκ : ∀ a, IsForm F (κ a))
    (ht : IsFreeTower grid κ C) {c t : ℝ} (hc : 0 < c)
    {i b j : ℕ} (hb : b ≤ j) (hj : i + j ≤ n) (μ : Fin 2)
    (hbound : ∀ x z, ancestor grid i x b = ancestor grid i z b →
      StarLe c (ancestor grid i x j)
        (fun Y => gradRow grid C i j x μ Y - gradRow grid C i j z μ Y) t)
    {x u v : X.Grp i} (hu : u ∈ cell (φ := φ) (L := L) (X := X) i b x)
    (hv : v ∈ cell (φ := φ) (L := L) (X := X) i b x) (y : X.Grp (i + j)) :
    |X.liftGradPred grid C i j (u, μ) y - X.liftGradPred grid C i j (v, μ) y| ≤
      t * expFiber (X.per (i + j)) c (y - X.liftAncestor grid i j x) := by
  let a := ancestor grid i ((X.per i).lift x) b
  obtain ⟨u', hup, hua⟩ := cell_lift hL hX i b (by omega) (a := a) ((mem_cell i b x u).mp hu)
  obtain ⟨v', hvp, hva⟩ := cell_lift hL hX i b (by omega) (a := a) ((mem_cell i b x v).mp hv)
  have he : (X.per (i + j)).proj (ancestor grid i u' j) = X.liftAncestor grid i j x := by
    rw [← ancestor_project hL hX i j hj, hup]
    exact (mem_cell i j x u).mp (cell_nested hL hX hb hj hu)
  rw [← hup, ← hvp, grad_fold hX hg hκ ht i j hj, grad_fold hX hg hκ ht i j hj]
  have hs (z : Lattice) : Summable (fun w : {w // (X.per (i + j)).proj w = y} =>
      gradRow (fun _ => ordinaryGrid φ L) C i j z μ w) :=
    (grad_summable hg ht i j z μ).subtype _
  rw [← (hs u').tsum_sub (hs v')]
  simpa only [he] using folded_star_entry (X.per (i + j)) hc
    (hbound u' v' (hua.trans hva.symm)) y

private theorem band_entry (hL : 0 < L) (hX : X.IsCompatible grid n)
    (hg : (ordinaryGrid φ L).IsRegular A) (hκ : ∀ a, IsForm F (κ a))
    (ht : IsFreeTower grid κ C) {c t : ℝ} (hc : 0 < c)
    {i h j k : ℕ} (hh : h < j) (hk : j ≤ k) (hj : i + j ≤ n) (μ : Fin 2)
    (hbound : ∀ x z, ancestor grid i x (h + 1) = ancestor grid i z (h + 1) →
      StarLe c (ancestor grid i x j)
        (fun Y => gradRow grid C i j x μ Y - gradRow grid C i j z μ Y) t)
    (x : X.Grp i) (y : X.Grp (i + j)) :
    |(X.liftBand grid i k h * X.liftGradPred grid C i j) (x, μ) y| ≤
      t * expFiber (X.per (i + j)) c (y - X.liftAncestor grid i j x) := by
  rw [band_apply (by omega : h < k)]
  refine abs_avg_sub_le (cell_nonempty i h x) (cell_nonempty i (h + 1) x) ?_
  intro u hu v hv
  exact pair_entry hL hX hg hκ ht hc (by omega : h + 1 ≤ j) hj μ hbound
    (cell_nested hL hX (by omega : h ≤ h + 1) (by omega) hu) hv y

private theorem matrix_bound (hL : 0 < L)
    (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) n)
    {i j : ℕ} (hj : i + j ≤ n) {c t : ℝ} (hc : 0 < c)
    (K : Matrix (EdgeOf (X.Grp i)) (X.Grp (i + j)) ℝ)
    (hentry : ∀ (x : X.Grp i) (μ : Fin 2) (y : X.Grp (i + j)),
      |K (x, μ) y| ≤ t * expFiber (X.per (i + j)) c
        (y - X.liftAncestor (fun _ => ordinaryGrid φ L) i j x)) :
    KernelLe (fun _ _ => 0) 0 K (t * DriftHighPrediction.latticeExpSum c)
      (2 * (L : ℝ) ^ (2 * j) * t * DriftHighPrediction.latticeExpSum c) := by
  let T := X.per (i + j)
  let a := X.liftAncestor (fun _ => ordinaryGrid φ L) i j
  have hr (x : X.Grp i) :
      ∑ y, t * expFiber T c (y - a x) = t * DriftHighPrediction.latticeExpSum c := by
    rw [← mul_sum, ← expFiber_sum T hc]
    exact congrArg (t * ·) ((Equiv.subRight (a x)).sum_comp (expFiber T c))
  have hcol (y : X.Grp (i + j)) :
      (∑ x : X.Grp i, ∑ _ : Fin 2, t * expFiber T c (y - a x)) =
        2 * (L : ℝ) ^ (2 * j) * t * DriftHighPrediction.latticeExpSum c := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    change (∑ x : X.Grp i, (2 : ℝ) * (t * expFiber T c (y - a x))) = _
    rw [sum_ancestor hL hX i j hj (fun b => 2 * (t * expFiber T c (y - b))),
      ← mul_sum, ← mul_sum]
    have he := (Equiv.subLeft y).sum_comp (expFiber T c)
    change (∑ b, expFiber T c (y - b)) = ∑ b, expFiber T c b at he
    rw [he, expFiber_sum T hc]
    ring
  change Bg.KernelBound (fun _ _ => 0) 0 (fun e y => K e y) _ _
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs, tsum_fintype]
  constructor
  · intro e
    exact ⟨Summable.of_finite, (sum_le_sum fun y _ => hentry e.1 e.2 y).trans_eq (hr e.1)⟩
  · intro y
    refine ⟨Summable.of_finite, ?_⟩
    rw [Fintype.sum_prod_type]
    exact (sum_le_sum fun x _ => sum_le_sum fun μ _ => hentry x μ y).trans_eq (hcol y)

private theorem improved_decay {l R G : ℝ} (hl : 0 < l) (hR : 0 ≤ R) (hG : 0 ≤ G)
    (hRl : R ≤ l ^ (1 / 2 : ℝ)) (b n : ℕ) :
    (G / l ^ b + G / l ^ b) * (R / l ^ 2) ^ n ≤
      (2 * G) / l ^ (b + n) * l ^ (-(1 / 2 : ℝ) * (n : ℝ)) := by
  have hratio : R / l ^ 2 ≤ l⁻¹ * l ^ (-(1 / 2 : ℝ)) := by
    calc
      _ ≤ l ^ (1 / 2 : ℝ) / l ^ 2 := div_le_div_of_nonneg_right hRl (by positivity)
      _ = _ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hl, ← Real.rpow_natCast l 2,
          div_eq_mul_inv, ← Real.rpow_neg hl.le, ← Real.rpow_add hl]
        norm_num
  calc
    _ ≤ (G / l ^ b + G / l ^ b) * (l⁻¹ * l ^ (-(1 / 2 : ℝ))) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)
    _ = _ := by
      rw [mul_pow, inv_pow, ← Real.rpow_natCast (l ^ (-(1 / 2 : ℝ))) n,
        ← Real.rpow_mul hl.le, pow_add]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

private theorem fine_matrices (hCancellation : LiftRowCancellation.Stmt)
    (hGradient : LiftGradRows.Stmt) : LiftBandFineMatrices.Stmt := by
  intro A F
  obtain ⟨c₀, R, LR, hc₀, hR, hcancel⟩ := hCancellation A F
  obtain ⟨c₁, G, LG, hc₁, hG, hgrad⟩ := hGradient A F
  let c := min c₀ c₁
  let E := DriftHighPrediction.latticeExpSum c
  have hc : 0 < c := lt_min hc₀ hc₁
  have hE : 0 < E := DriftHighPrediction.latticeExpSum_pos hc
  refine ⟨4 * G * E, 1 / 2, max (max LR LG) ⌈R ^ 2⌉₊, by positivity, by norm_num, ?_⟩
  intro φ L hφ hL hthreshold
  dsimp only
  intro hg κ C hκ ht i k h j X hh hk hX
  let g := fun _ : ℕ => ordinaryGrid φ L
  have hL₀ : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL₀
  have hLR : LR ≤ L := le_trans (le_max_left LR LG) ((le_max_left _ _).trans hthreshold)
  have hLG : LG ≤ L := le_trans (le_max_right LR LG) ((le_max_left _ _).trans hthreshold)
  have hRl : R ≤ (L : ℝ) ^ (1 / 2 : ℝ) := by
    have hb : R ^ 2 ≤ (L : ℝ) := Nat.ceil_le.mp ((le_max_right _ _).trans hthreshold)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hR.le]
    exact Real.sqrt_le_sqrt hb
  have hrow (a m : ℕ) (x : Lattice) (μ : Fin 2) :
      StarLe c (ancestor g a x m) (gradRow g C a m x μ) (G / (L : ℝ) ^ m) := by
    have hb := hgrad φ L hφ hL hLG hg κ C hκ ht a m x μ
    apply star_rate ?_ (min_le_right c₀ c₁)
    change StarLe c₁ (ancestor g a x m) (fun Y => gradRow g C a m x μ Y) _
    simpa only [gradRow_eq_diff] using hb
  let b := h + 1
  let r := j - b
  let d := (L : ℝ) ^ (-(1 / 2 : ℝ) * (r : ℝ))
  let t := 2 * G / (L : ℝ) ^ j * d
  have hj : j = b + r := by dsimp [b, r]; omega
  have hbound (μ : Fin 2) (x z : Lattice) (he : ancestor g i x b = ancestor g i z b) :
      StarLe c (ancestor g i x j) (fun Y => gradRow g C i j x μ Y - gradRow g C i j z μ Y)
        t := by
    have hs := pair_bound hc hg ht hrow
      (fun a => hcancel c hc (min_le_left _ _) φ L hφ hL hLR hg (κ a) (C a) (hκ a) (ht.cov a))
      i b r x z μ he
    have hdecay := improved_decay hLr hR.le hG.le hRl b r
    rw [← hj] at hs hdecay
    exact fun S => (hs S).trans hdecay
  have hK := matrix_bound hL₀ hX (by omega : i + j ≤ i + k) hc
    (X.liftBand g i k h * X.liftGradPred g C i j)
    (fun x μ y => band_entry hL₀ hX hg hκ ht hc hh hk (by omega) μ (hbound μ) x y)
  have hs : 0 < (L : ℝ) ^ j := pow_pos hLr _
  have hd : 0 ≤ d := (Real.rpow_pos_of_pos hLr _).le
  have hjh : j - h - 1 = r := by dsimp [r, b]; omega
  rw [hjh]
  constructor
  · intro x
    refine ⟨(hK.1 x).1, (hK.1 x).2.trans ?_⟩
    change t * E ≤ (4 * G * E) / (L : ℝ) ^ j * d
    dsimp only [t]
    calc
      _ = (2 * G * E) / (L : ℝ) ^ j * d := by ring
      _ ≤ _ := by gcongr; linarith
  · intro y
    refine ⟨(hK.2 y).1, (hK.2 y).2.trans_eq ?_⟩
    change 2 * (L : ℝ) ^ (2 * j) * t * E = (4 * G * E) * (L : ℝ) ^ j * d
    rw [mul_comm 2 j, pow_mul]
    dsimp only [t]
    field_simp
    ring

end

end LiftBandFine

theorem LiftBandFineMatrices.proof_of (hCancellation : LiftRowCancellation.Stmt)
    (hGradient : LiftGradRows.Stmt) : LiftBandFineMatrices.Stmt :=
  LiftBandFine.fine_matrices hCancellation hGradient

end SigmaModel
