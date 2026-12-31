module

public import YMFlow.M2.Statements.Contraction
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M2.Proofs.Pullback.Sums
import YMFlow.Lib.Gaussian.Gaussian03
import YMFlow.Lib.LatticeSym.PJ1
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Series.Series03
import YMFlow.Lib.Series.Series07
import YMFlow.Lib.Gaussian.XU2

/-!
# x.pullback ((e.pullback) and the next sentence, 10:157-162)

The coefficient of `J^*F` at `E` is at most `Σ_fs Π_s |J(f_s, E_s)| |F(fs)|` (`coef_le`); the diameter of
`E` is at most that of `fs` plus `2 Σ_s |f_s - bE_s|` (`weight_le`); summing over the other links with
the uniform decay of `J` (M1 Uniform) gives (e.pullback) (`chain`), its sup form, and the absolute
convergence of the coefficients (`abs_le`). The comparison of the operator norm with the largest
coefficient (`norm_le_card_pow`, shared with M2 `Proofs/NormEquiv/Coord.lean`) is the library's (`Lib.Gaussian.XU2`);
`nnnorm_tsum_le`, `coe_nnnorm_real` and the instance `normSMulCML` from M1 `Proofs/Scaling/Kernel.lean`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Pullback

open YMFlow YMFlow.M2

variable {N : ℕ}

attribute [local instance] Lib.Resolvent.normSMulCML

/-! ## The operator norm against the largest coefficient (copied from x.normequiv) -/

/-- `‖M‖ ≤ D^l · (largest coefficient)` (x.normequiv `PartCoord`, second half). -/
private theorem nnnorm_le_coord {l : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    (‖M‖₊ : ℝ≥0∞) ≤ (Fintype.card (LieIdx N) : ℝ≥0∞) ^ l * coordDerivMax (N := N) (fun X => M X) := by
  have hK : coordDerivMax (N := N) (fun X => M X) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (iSup_le fun α => Lib.Gaussian.coe_basis_le M α)
  have hc : ∀ α : Fin l → LieIdx N, ‖M (fun i => lieBasis N (α i))‖ ≤
      (coordDerivMax (N := N) (fun X => M X)).toReal := fun α => by
    have h : (‖M (fun i => lieBasis N (α i))‖₊ : ℝ≥0∞) ≤ coordDerivMax (N := N) (fun X => M X) :=
      le_iSup (fun α : Fin l → LieIdx N => (‖M (fun i => lieBasis N (α i))‖₊ : ℝ≥0∞)) α
    simpa using ENNReal.toReal_mono hK h
  have h2 := Lib.Gaussian.norm_le_card_pow M ENNReal.toReal_nonneg hc
  calc (‖M‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖M‖ := (ofReal_norm M).symm
    _ ≤ ENNReal.ofReal ((Fintype.card (LieIdx N) : ℝ) ^ l *
        (coordDerivMax (N := N) (fun X => M X)).toReal) := ENNReal.ofReal_le_ofReal h2
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]

/-! ## The coefficients of `J^*F` -/

/-- `|J^*F(E)| ≤ Σ_fs Π_s |J(f_s, E_s)| |F(fs)|` in the largest coefficient (10:162). -/
theorem coef_le (J : Kern) {l : ℕ} (F : Form N l) (E : Fin l → Link ℤ) :
    coordDerivMax (N := N) (fun Xs => formPullK J F E Xs) ≤
      ∑' fs : Fin l → Link ℤ, ENNReal.ofReal (∏ s, |J (fs s) (E s)|) *
        coordDerivMax (N := N) (fun Xs => F fs Xs) := by
  refine iSup_le fun as => ?_
  unfold formPullK
  by_cases hs : Summable fun fs : Fin l → Link ℤ => (∏ s, J (fs s) (E s)) • F fs
  · beta_reduce
    rw [← (ContinuousMultilinearMap.hasSum_eval hs.hasSum fun i => lieBasis N (as i)).tsum_eq]
    refine (Lib.Resolvent.nnnorm_tsum_le _).trans (ENNReal.tsum_le_tsum fun fs => ?_)
    rw [smul_apply, smul_eq_mul, nnnorm_mul, ENNReal.coe_mul,
      Lib.Misc.enorm_eq, Finset.abs_prod]
    exact mul_le_mul_right
      (le_iSup (fun as : Fin l → LieIdx N => (‖F fs fun i => lieBasis N (as i)‖₊ : ℝ≥0∞)) as) _
  · rw [tsum_eq_zero_of_not_summable hs]
    simp

/-! ## The weights -/

/-- The weight `|J(f,e)| (1 + 2|f - be|)^D`. -/
def gw (J : Kern) (b : ℕ) (D : ℝ) (f e : Link ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (|J f e| * (1 + 2 * (pdist f.1 (coarseZ b e.1) : ℝ)) ^ D)

/-- `(1 + diam E)^D ≤ (1 + diam fs)^D Π_s (1 + 2|f_s - bE_s|)^D` (10:162). -/
theorem weight_le {b : ℕ} (hb : 1 ≤ b) {D : ℝ} (hD : 0 ≤ D) {l : ℕ} (E fs : Fin l → Link ℤ) :
    (1 + (tupleDiam E : ℝ)) ^ D ≤
      (1 + (tupleDiam fs : ℝ)) ^ D * ∏ s, (1 + 2 * (pdist (fs s).1 (coarseZ b (E s).1) : ℝ)) ^ D := by
  have h1 : (tupleDiam E : ℝ) ≤
      tupleDiam fs + 2 * ∑ s, (pdist (fs s).1 (coarseZ b (E s).1) : ℝ) := by
    exact_mod_cast Lib.LatticeSym.tupleDiam_le hb E fs
  have h2 := one_add_sum_le_prod (fun s => 2 * (pdist (fs s).1 (coarseZ b (E s).1) : ℝ))
    (fun s => by positivity)
  rw [Finset.mul_sum] at h1
  rw [Real.finsetProd_rpow _ _ (fun s _ => by positivity),
    ← Real.mul_rpow (by positivity) (Finset.prod_nonneg fun s _ => by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hD
  have hS : 0 ≤ ∑ s, 2 * (pdist (fs s).1 (coarseZ b (E s).1) : ℝ) :=
    Finset.sum_nonneg fun s _ => by positivity
  have hd : (0 : ℝ) ≤ tupleDiam fs := Nat.cast_nonneg _
  calc 1 + (tupleDiam E : ℝ) ≤ (1 + tupleDiam fs) * (1 + ∑ s, 2 * (pdist (fs s).1 (coarseZ b (E s).1) : ℝ)) := by
        nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

private theorem termA {b : ℕ} (hb : 1 ≤ b) {D : ℝ} (hD : 0 ≤ D) (J : Kern) {l : ℕ}
    (E fs : Fin l → Link ℤ) (T : ℝ≥0∞) :
    ENNReal.ofReal ((1 + (tupleDiam E : ℝ)) ^ D) * (ENNReal.ofReal (∏ s, |J (fs s) (E s)|) * T) ≤
      ENNReal.ofReal ((1 + (tupleDiam fs : ℝ)) ^ D) * (∏ s, gw J b D (fs s) (E s)) * T := by
  unfold gw
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_prod_of_nonneg (fun s _ => by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) T
  rw [Finset.prod_mul_distrib, mul_comm (∏ s, |J (fs s) (E s)|), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_le hb hD E fs) (Finset.prod_nonneg fun s _ => abs_nonneg _)

/-- `Σ_es Π_s g(f_s, e_s) ≤ B^l` when every row sum of `g` is at most `B`. -/
private theorem tsum_prod_le (g : Link ℤ → Link ℤ → ℝ≥0∞) {B : ℝ≥0∞} (hB : ∀ f, ∑' e, g f e ≤ B)
    {l : ℕ} (fs : Fin l → Link ℤ) : ∑' es : Fin l → Link ℤ, ∏ s, g (fs s) (es s) ≤ B ^ l := by
  rw [Lib.Series.tsum_pi_prod l (fun s e => g (fs s) e)]
  calc ∏ s, ∑' e, g (fs s) e ≤ ∏ _s : Fin l, B := Finset.prod_le_prod' fun s _ => hB (fs s)
    _ = B ^ l := by simp

/-- (e.pullback) with the weights `g`: `‖J^*F‖_{e,D} ≤ B^{l'} Σ_f g(f,e) ‖F‖_{f,D}`. -/
theorem chain {J : Kern} {b : ℕ} (hb : 1 ≤ b) {D : ℝ} (hD : 0 ≤ D) {B : ℝ≥0∞}
    (hrow : ∀ f, ∑' e', gw J b D f e' ≤ B) {l' : ℕ} (F : Form N (l' + 1)) (e : Link ℤ) :
    (formPullK J F).rowNorm e D ≤ B ^ l' * ∑' f0, gw J b D f0 e * F.rowNorm f0 D := by
  unfold Form.rowNorm
  calc _ ≤ ∑' es : Fin l' → Link ℤ, ∑' fs : Fin (l' + 1) → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam fs : ℝ)) ^ D) *
          (∏ s, gw J b D (fs s) ((Fin.cons e es : Fin (l' + 1) → Link ℤ) s)) *
          coordDerivMax (N := N) (fun Xs => F fs Xs) := by
        refine ENNReal.tsum_le_tsum fun es => ?_
        refine (mul_le_mul_right (coef_le J F _) _).trans ?_
        rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum fun fs => termA hb hD J _ fs _
    _ = ∑' f0 : Link ℤ, ∑' fs : Fin l' → Link ℤ, ∑' es : Fin l' → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons f0 fs : Fin (l' + 1) → Link ℤ) : ℝ)) ^ D) *
          (∏ s, gw J b D ((Fin.cons f0 fs : Fin (l' + 1) → Link ℤ) s)
            ((Fin.cons e es : Fin (l' + 1) → Link ℤ) s)) *
          coordDerivMax (N := N) (fun Xs => F (Fin.cons f0 fs) Xs) := by
        rw [ENNReal.tsum_comm, Lib.Series.tsum_cons]
    _ ≤ ∑' f0 : Link ℤ, ∑' fs : Fin l' → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons f0 fs : Fin (l' + 1) → Link ℤ) : ℝ)) ^ D) *
          coordDerivMax (N := N) (fun Xs => F (Fin.cons f0 fs) Xs) * (gw J b D f0 e * B ^ l') := by
        refine ENNReal.tsum_le_tsum fun f0 => ENNReal.tsum_le_tsum fun fs => ?_
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        calc _ = ENNReal.ofReal ((1 + (tupleDiam (Fin.cons f0 fs : Fin (l' + 1) → Link ℤ) : ℝ)) ^ D) *
              coordDerivMax (N := N) (fun Xs => F (Fin.cons f0 fs) Xs) *
              (gw J b D f0 e * ∑' es : Fin l' → Link ℤ, ∏ s, gw J b D (fs s) (es s)) := by
              rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
              exact tsum_congr fun es => by ring
          _ ≤ _ := mul_le_mul_right (mul_le_mul_right (tsum_prod_le _ hrow fs) _) _
    _ = _ := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun f0 => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun fs => by ring

/-- `g(f,e) ≤ 2^D |J(f,e)|(1 + |f - be|)^D`. -/
private theorem gw_le_two (J : Kern) (b : ℕ) {D : ℝ} (hD : 0 ≤ D) (f e : Link ℤ) :
    gw J b D f e ≤ ENNReal.ofReal (2 ^ D) *
      ENNReal.ofReal (|J f e| * (1 + (pdist f.1 (coarseZ b e.1) : ℝ)) ^ D) := by
  unfold gw
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set d : ℝ := (pdist f.1 (coarseZ b e.1) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h : (1 + 2 * d) ^ D ≤ 2 ^ D * (1 + d) ^ D := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hD
  calc |J f e| * (1 + 2 * d) ^ D ≤ |J f e| * (2 ^ D * (1 + d) ^ D) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

/-- `|J(f,e)|(1 + |f - be|)^D ≤ g(f,e)`. -/
private theorem one_le_gw (J : Kern) (b : ℕ) {D : ℝ} (hD : 0 ≤ D) (f e : Link ℤ) :
    ENNReal.ofReal (|J f e| * (1 + (pdist f.1 (coarseZ b e.1) : ℝ)) ^ D) ≤ gw J b D f e := by
  unfold gw
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
      (pdist f.1 (coarseZ b e.1) : ℝ))]) hD) (abs_nonneg _))

/-- The sum of the absolute terms of a coefficient of `J^*F` (10:159) against the right side of
(e.pullback). -/
theorem abs_le {J : Kern} {CJ : ℝ} (hJ0 : ∀ f e, |J f e| ≤ CJ) (b : ℕ) {D : ℝ} (hD : 0 ≤ D)
    {l' : ℕ} (F : Form N (l' + 1)) (e : Link ℤ) (es : Fin l' → Link ℤ) :
    ∑' fs : Fin (l' + 1) → Link ℤ,
        ENNReal.ofReal (∏ s, |J (fs s) ((Fin.cons e es : Fin (l' + 1) → Link ℤ) s)|) *
          coordDerivMax (N := N) (fun Xs => F fs Xs) ≤
      ENNReal.ofReal CJ ^ l' * ∑' f0 : Link ℤ,
        ENNReal.ofReal (|J f0 e| * (1 + (pdist f0.1 (coarseZ b e.1) : ℝ)) ^ D) * F.rowNorm f0 D := by
  rw [Lib.Series.tsum_cons, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun f0 => ?_
  unfold Form.rowNorm
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun fs => ?_
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_prod_of_nonneg (fun s _ => abs_nonneg _)]
  have h1 : ∏ s, ENNReal.ofReal |J (fs s) (es s)| ≤ ENNReal.ofReal CJ ^ l' := by
    calc ∏ s, ENNReal.ofReal |J (fs s) (es s)| ≤ ∏ _s : Fin l', ENNReal.ofReal CJ :=
          Finset.prod_le_prod' fun s _ => ENNReal.ofReal_le_ofReal (hJ0 _ _)
      _ = _ := by simp
  have h2 : ENNReal.ofReal |J f0 e| ≤
      ENNReal.ofReal (|J f0 e| * (1 + (pdist f0.1 (coarseZ b e.1) : ℝ)) ^ D) :=
    ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_rpow (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
        (pdist f0.1 (coarseZ b e.1) : ℝ))]) hD))
  have h3 : (1 : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons f0 fs : Fin (l' + 1) → Link ℤ) : ℝ)) ^ D) :=
    ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
      (tupleDiam (Fin.cons f0 fs : Fin (l' + 1) → Link ℤ) : ℝ))]) hD)
  set T := coordDerivMax (N := N) (fun Xs => F (Fin.cons f0 fs) Xs)
  calc (ENNReal.ofReal |J f0 e| * ∏ s, ENNReal.ofReal |J (fs s) (es s)|) * T
      ≤ ENNReal.ofReal (|J f0 e| * (1 + (pdist f0.1 (coarseZ b e.1) : ℝ)) ^ D) *
          ENNReal.ofReal CJ ^ l' * (ENNReal.ofReal
            ((1 + (tupleDiam (Fin.cons f0 fs : Fin (l' + 1) → Link ℤ) : ℝ)) ^ D) * T) :=
        mul_le_mul' (mul_le_mul' h2 h1) (le_mul_of_one_le_left' h3)
    _ = _ := by ring

/-- **x.pullback**. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Uniform.Stmt N ε K) → _root_.YMFlow.M2.Pullback.Stmt N ε K := by
  intro N ε K hU D hD l' _
  obtain ⟨c, CJ, hc, hCJ, hm⟩ := hU
  have hb : 1 ≤ K.b := by have := K.three_le_b; omega
  set B := Lib.Series.bigB c CJ D with hBdef
  have hBt : B ≠ ⊤ := Lib.Series.bigB_ne_top hc CJ D
  set B' := B.toReal + 1 with hB'
  have hB'0 : 0 ≤ B' := by positivity
  have hBB : B ≤ ENNReal.ofReal B' := by
    rw [← ENNReal.ofReal_toReal hBt]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hB1 : 1 ≤ ENNReal.ofReal B' := ENNReal.one_le_ofReal.2 (by linarith [ENNReal.toReal_nonneg (a := B)])
  have hC : ENNReal.ofReal (2 ^ D * B' ^ (l' + 1)) =
      ENNReal.ofReal (2 ^ D) * (ENNReal.ofReal B' ^ l' * ENNReal.ofReal B') := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hB'0, pow_succ]
  have hK1 : B ^ l' * ENNReal.ofReal (2 ^ D) ≤ ENNReal.ofReal (2 ^ D * B' ^ (l' + 1)) := by
    rw [hC, mul_comm]
    exact mul_le_mul_right (le_mul_of_le_of_one_le (pow_le_pow_left₀ zero_le hBB l') hB1) _
  have hK2 : B ^ l' * ENNReal.ofReal (2 ^ D) * B ≤ ENNReal.ofReal (2 ^ D * B' ^ (l' + 1)) := by
    rw [hC, mul_comm (B ^ l'), mul_assoc]
    exact mul_le_mul_right (mul_le_mul' (pow_le_pow_left₀ zero_le hBB l') hBB) _
  refine ⟨2 ^ D * B' ^ (l' + 1), by positivity, fun m F e => ?_⟩
  have hJ : ∀ f e : Link ℤ, |Jseq K.params m f e| ≤
      CJ * Real.exp (-(c * (pdist f.1 (coarseZ K.b e.1) : ℝ))) := (hm m).2.1
  have hJ0 : ∀ f e : Link ℤ, |Jseq K.params m f e| ≤ CJ := fun f e =>
    (hJ f e).trans (mul_le_of_le_one_right hCJ.le (Real.exp_le_one_iff.2 (by
      have : (0 : ℝ) ≤ (pdist f.1 (coarseZ K.b e.1) : ℝ) := Nat.cast_nonneg _
      nlinarith)))
  set RHS := ∑' f : Link ℤ, ENNReal.ofReal (|Jseq K.params m f e| *
    (1 + (pdist f.1 (coarseZ K.b e.1) : ℝ)) ^ D) * F.rowNorm f D with hRHS
  have h1 : (formPullK (Jseq K.params m) F).rowNorm e D ≤ B ^ l' * ENNReal.ofReal (2 ^ D) * RHS := by
    refine (chain hb hD (Lib.Series.row_le (D := D) hb hc hCJ.le hJ) F e).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [hRHS, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun f0 => ?_
    rw [← mul_assoc]
    exact mul_le_mul_left (gw_le_two _ _ hD f0 e) _
  have h2 : RHS ≤ B * ⨆ f : Link ℤ, F.rowNorm f D := by
    calc RHS ≤ ∑' f : Link ℤ, ENNReal.ofReal (|Jseq K.params m f e| *
          (1 + (pdist f.1 (coarseZ K.b e.1) : ℝ)) ^ D) * ⨆ f : Link ℤ, F.rowNorm f D :=
          ENNReal.tsum_le_tsum fun f => mul_le_mul_right (le_iSup (fun f => F.rowNorm f D) f) _
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_right]
          exact mul_le_mul_left ((ENNReal.tsum_le_tsum fun f => one_le_gw _ _ hD f e).trans
            (Lib.Series.col_le (D := D) hc hCJ.le hJ e)) _
  refine ⟨h1.trans (mul_le_mul_left hK1 _), ?_, fun hfin es => ?_⟩
  · calc _ ≤ B ^ l' * ENNReal.ofReal (2 ^ D) * (B * ⨆ f : Link ℤ, F.rowNorm f D) :=
          h1.trans (mul_le_mul_right h2 _)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_left hK2 _
  · have hle : ∑' fs : Fin (l' + 1) → Link ℤ, (‖(∏ s, Jseq K.params m (fs s)
          ((Fin.cons e es : Fin (l' + 1) → Link ℤ) s)) • F fs‖₊ : ℝ≥0∞) ≤
        (Fintype.card (LieIdx N) : ℝ≥0∞) ^ (l' + 1) * (ENNReal.ofReal CJ ^ l' * RHS) := by
      calc _ ≤ ∑' fs : Fin (l' + 1) → Link ℤ, (Fintype.card (LieIdx N) : ℝ≥0∞) ^ (l' + 1) *
            (ENNReal.ofReal (∏ s, |Jseq K.params m (fs s) ((Fin.cons e es : Fin (l' + 1) → Link ℤ) s)|) *
              coordDerivMax (N := N) (fun Xs => F fs Xs)) := by
            refine ENNReal.tsum_le_tsum fun fs => ?_
            rw [nnnorm_smul, ENNReal.coe_mul, Lib.Misc.enorm_eq, Finset.abs_prod]
            exact (mul_le_mul_right (nnnorm_le_coord (F fs)) _).trans_eq (by ring)
        _ = _ := ENNReal.tsum_mul_left
        _ ≤ _ := mul_le_mul_right (abs_le hJ0 K.b hD F e es) _
    have hne : ∑' fs : Fin (l' + 1) → Link ℤ, (‖(∏ s, Jseq K.params m (fs s)
          ((Fin.cons e es : Fin (l' + 1) → Link ℤ) s)) • F fs‖₊ : ℝ≥0∞) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hfin)) hle
    simpa only [coe_nnnorm] using ENNReal.tsum_coe_ne_top_iff_summable_coe.1 hne

end YMFlow.M2.Proofs.Pullback
