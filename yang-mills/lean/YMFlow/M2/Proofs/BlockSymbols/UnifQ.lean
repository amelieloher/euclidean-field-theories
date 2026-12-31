module

public import YMFlow.M2.Proofs.BlockSymbols.Unif
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Lib.Taylor.Taylor30
import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# x.blocksymbols, helper: `Q'` and `∇̃` decay uniformly in `X`

* `Q'` (11:162): its row `y = 0` at the coarse link `f = (0,d)` is `[tⁿ]` of `t ↦ ⟨u_α, D L_d(tv_X)w⟩`, with
  `L_d = log q_d ∘ exp` near `0` (library `Lq`, smooth: `contDiffAt_Lq`), the line `v_X = (1, 0, Ã|_{XB})`
  (`|v_X| ≤ 3R₀b + 2`) and the direction `w` of the fine link (`qD_line`). So it is
  `D^{n+1}L_d(0)[v_X,…,v_X,w]/n!` (`taylorCoeff_line`), bounded by finitely many numbers independent of `X`;
  it vanishes unless the fine link lies within `R₀b` of `0` (`qPrime_unif`).
* `∇̃` (11:162): its row is the Taylor data of `Ad(exp(tθX))` (library `gF`, `TD_Ead`), of range one
  (`gradTilde_unif`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.Series

variable {N : ℕ}

/-! ## Taylor coefficients along a line -/

/-- `[tⁿ] Φ(tv) = DⁿΦ(0)[v,…,v]/n!`. -/
theorem taylorCoeff_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : E → ℝ} {n : ℕ}
    (hΦ : ContDiffAt ℝ n Φ 0) (v : E) :
    taylorCoeff n (fun t : ℝ => Φ (t • v)) = iteratedFDeriv ℝ n Φ 0 (fun _ => v) / n.factorial := by
  set L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hL : ∀ t, L t = t • v := fun t => by simp [L]
  have h0 : L 0 = 0 := by simp [L]
  have hf : (fun t : ℝ => Φ (t • v)) = Φ ∘ L := by funext t; simp [hL]
  unfold taylorCoeff
  rw [hf, iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_comp_right_at L (by rwa [h0]) le_rfl, h0]
  simp [hL]

theorem abs_taylorCoeff_line_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : E → ℝ} {n : ℕ}
    (hΦ : ContDiffAt ℝ n Φ 0) (v : E) :
    |taylorCoeff n (fun t : ℝ => Φ (t • v))| ≤ ‖iteratedFDeriv ℝ n Φ 0‖ * ‖v‖ ^ n := by
  rw [taylorCoeff_line hΦ v, abs_div, Nat.abs_cast]
  have h1 := (iteratedFDeriv ℝ n Φ 0).le_opNorm (fun _ => v)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs] at h1
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
  exact (div_le_self (abs_nonneg _) hf).trans h1

/-- A fine point `bz + r` is at distance at least `|z| - 1` from `0`. -/
theorem pdist_cell_zero_ge (b : ℕ) (hb : 0 < b) (z : Pt ℤ) (j : CellIdx b N) :
    (pdist z 0 : ℝ) ≤ pdist (j.link z).1 0 + 1 := by
  have h : pdist z 0 ≤ pdist (j.link z).1 0 + 1 := by
    rw [YMFlow.Lib.LatticeSym.pdist_le_iff]
    intro k
    have hk := YMFlow.Lib.LatticeSym.natAbs_le_pdist (j.link z).1 0 k
    simp only [CellIdx.link, Pi.zero_apply, sub_zero] at hk ⊢
    have hr := (j.1 k).isLt
    have hbz : (1 : ℤ) ≤ b := by exact_mod_cast hb
    have key : |z k| ≤ |(b : ℤ) * z k + ((j.1 k : ℕ) : ℤ)| + 1 := by
      set r' : ℤ := ((j.1 k : ℕ) : ℤ)
      have h0' : 0 ≤ r' := by positivity
      have h1' : r' < b := by simp only [r']; exact_mod_cast hr
      have hb1 : (0 : ℤ) ≤ (b : ℤ) - 1 := by linarith
      rcases lt_trichotomy (z k) 0 with hz | hz | hz
      · rw [abs_of_neg hz]
        have hz1 : (0 : ℤ) ≤ -z k - 1 := by linarith
        nlinarith [mul_nonneg hb1 hz1, neg_abs_le ((b : ℤ) * z k + r')]
      · rw [hz, abs_zero]; positivity
      · rw [abs_of_pos hz]
        have hz1 : (0 : ℤ) ≤ z k - 1 := by linarith
        nlinarith [mul_nonneg hb1 hz1, le_abs_self ((b : ℤ) * z k + r')]
    have e1 : ((z k).natAbs : ℤ) = |z k| := Int.natCast_natAbs _
    have e2 : ((((b : ℤ) * z k + ((j.1 k : ℕ) : ℤ))).natAbs : ℤ) =
        |(b : ℤ) * z k + ((j.1 k : ℕ) : ℤ)| := Int.natCast_natAbs _
    omega
  exact_mod_cast h

/-! ## `Q'` -/

section Q

variable {ε : ℝ} (K : Construction N ε)

/-- The domain of `Lq`: `(t, b, v)`. -/
abbrev EQ : Type := ℝ × ((XB K → Lie N) × (XB K → Lie N))

/-- `x ↦ ⟨u_α, D L_d(x) w⟩`. -/
def phiQ (d : Dir) (α : LieIdx N) (w : EQ K) (x : EQ K) : ℝ :=
  inner ℝ (lieBasis N α) (fderiv ℝ (Lq K d 0) x w)

/-- The line `t ↦ (t, 0, tÃ)` through the fields `Ũ^{(t)}` on the links of `XB`. -/
def vQ (X : Lie N) : EQ K := (1, (0, rB (XB K) 0 (aT K.b X)))

/-- The direction of `Y` at the fine link `e`. -/
def wQ (e : Link ℤ) (Y : Lie N) : EQ K := (0, (rv (XB K) 0 e Y, 0))

theorem contDiffAt_phiQ (d : Dir) (α : LieIdx N) (w : EQ K) : ContDiffAt ℝ 2 (phiQ K d α w) 0 := by
  have h3 := contDiffAt_Lq K d 0 (YMFlow.Lib.Misc.q_one K d) 3
  have hF : ContDiffAt ℝ 2 (fderiv ℝ (Lq K d 0)) 0 := h3.fderiv_right (by norm_num)
  exact (innerSL ℝ (lieBasis N α)).contDiff.contDiffAt.comp 0
    ((ContinuousLinearMap.apply ℝ (Lie N) w).contDiff.contDiffAt.comp 0 hF)

theorem magA1_zero (X : Lie N) (d : Dir) : magA1 X ((0 : Pt ℤ), d) = 0 := by
  simp [magA1]

/-- Near `t = 0`, `⟨u_α, Q'_{(0,d)}(Y at e)⟩` at `Ũ^{(t)}` is `φ(tv_X)`. -/
theorem qD_line (X : Lie N) (d : Dir) (α : LieIdx N) (e : Link ℤ) (Y : Lie N) :
    (fun t => inner ℝ (lieBasis N α) (qDerivAt K (magTilde K.b X t) (magField X t) ((0 : Pt ℤ), d) e Y))
      =ᶠ[𝓝 0] fun t => phiQ K d α (wQ K e Y) (t • vQ K X) := by
  have hL1 := (contDiffAt_Lq K d 0 (YMFlow.Lib.Misc.q_one K d) 1).eventually (by simp)
  have ht : Tendsto (fun t : ℝ => t • vQ K X) (𝓝 0) (𝓝 0) := by
    exact (continuous_id.smul continuous_const : Continuous fun t : ℝ => t • vQ K X).tendsto' 0 0 (by simp)
  filter_upwards [ht.eventually hL1] with t hdt
  have hpt : (t, ((0 : XB K → Lie N), t • rB (XB K) (coarseZ K.b ((0 : Pt ℤ), d).1) (aT K.b X))) =
      t • vQ K X := by
    simp [vQ, Lib.LatticeSym.pdist_coarse_zero]
  have hD : DifferentiableAt ℝ (Lq K ((0 : Pt ℤ), d).2 (magA1 X ((0 : Pt ℤ), d)))
      (t, ((0 : XB K → Lie N), t • rB (XB K) (coarseZ K.b ((0 : Pt ℤ), d).1) (aT K.b X))) := by
    rw [hpt, magA1_zero]; exact hdt.differentiableAt (by norm_num)
  rw [qDerivAt_eq K X t _ e Y hD, hpt, magA1_zero]
  simp only [phiQ, wQ, Lib.LatticeSym.pdist_coarse_zero]

/-- The row `y = 0` of `Q'`. -/
theorem qPrime_row (X : Lie N) (n : Fin 3) (z : Pt ℤ) (a : CellIdx 1 N) (a' : CellIdx K.b N) :
    qPrime K X n 0 z a a' =
      taylorCoeff n (fun t => phiQ K a.2.1 a.2.2 (wQ K (a'.link z) (lieBasis N a'.2.2)) (t • vQ K X)) := by
  rw [qPrime_apply, Tq]
  exact YMFlow.Lib.Misc.taylorCoeff_congr (qD_line K X a.2.1 a.2.2 _ _) n

theorem mem_XB_pdist {l : Link ℤ} (hl : l ∈ XB K) : pdist l.1 0 ≤ K.R₀ * K.b := by
  simp only [XB, ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at hl
  refine YMFlow.Lib.LatticeSym.pdist_le_of fun k => ?_
  rw [Pi.zero_apply, sub_zero, abs_le]
  have := hl.1 k
  push_cast at this ⊢
  exact ⟨this.1, this.2⟩

/-- `|v_X| ≤ 3R₀b + 2`. -/
theorem norm_vQ_le (X : Lie N) (hX : ‖X‖ = 1) : ‖vQ K X‖ ≤ 3 * (K.R₀ * K.b : ℕ) + 2 := by
  have hb : 0 < K.b := by have := K.three_le_b; omega
  have hR : (0 : ℝ) ≤ (K.R₀ * K.b : ℕ) := Nat.cast_nonneg _
  have hρ : ‖rB (XB K) 0 (aT K.b X)‖ ≤ 3 * (K.R₀ * K.b : ℕ) + 1 := by
    refine norm_rB_le _ _ _ (by positivity) fun l hl => ?_
    rw [add_zero]
    refine (norm_aT_le K.b hb X hX _).trans ?_
    have := mem_XB_pdist K hl
    have h' : (pdist l.1 0 : ℝ) ≤ (K.R₀ * K.b : ℕ) := by exact_mod_cast this
    linarith
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · simp only [vQ, norm_one]; linarith
  · simp only [vQ, norm_zero]; positivity
  · exact hρ.trans (by linarith)

/-- The finitely many constants `‖DⁿΦ(0)‖`. -/
def MQ : ℝ := ∑ d : Dir, ∑ α : LieIdx N, ∑ l ∈ XB K, ∑ β : LieIdx N, ∑ m : Fin 3,
  ‖iteratedFDeriv ℝ m (phiQ K d α (wQ K l (lieBasis N β))) 0‖

theorem MQ_nonneg : 0 ≤ MQ K := by unfold MQ; positivity

theorem le_MQ (d : Dir) (α : LieIdx N) {l : Link ℤ} (hl : l ∈ XB K) (β : LieIdx N) (m : Fin 3) :
    ‖iteratedFDeriv ℝ m (phiQ K d α (wQ K l (lieBasis N β))) 0‖ ≤ MQ K := by
  unfold MQ
  refine le_trans ?_ (Finset.single_le_sum (f := fun d' : Dir => ∑ α' : LieIdx N, ∑ l' ∈ XB K,
    ∑ β' : LieIdx N, ∑ m' : Fin 3, ‖iteratedFDeriv ℝ m' (phiQ K d' α' (wQ K l' (lieBasis N β'))) 0‖)
    (fun _ _ => by positivity) (Finset.mem_univ d))
  refine le_trans ?_ (Finset.single_le_sum (f := fun α' : LieIdx N => ∑ l' ∈ XB K,
    ∑ β' : LieIdx N, ∑ m' : Fin 3, ‖iteratedFDeriv ℝ m' (phiQ K d α' (wQ K l' (lieBasis N β'))) 0‖)
    (fun _ _ => by positivity) (Finset.mem_univ α))
  refine le_trans ?_ (Finset.single_le_sum (f := fun l' : Link ℤ =>
    ∑ β' : LieIdx N, ∑ m' : Fin 3, ‖iteratedFDeriv ℝ m' (phiQ K d α (wQ K l' (lieBasis N β'))) 0‖)
    (fun _ _ => by positivity) hl)
  refine le_trans ?_ (Finset.single_le_sum (f := fun β' : LieIdx N =>
    ∑ m' : Fin 3, ‖iteratedFDeriv ℝ m' (phiQ K d α (wQ K l (lieBasis N β'))) 0‖)
    (fun _ _ => by positivity) (Finset.mem_univ β))
  exact Finset.single_le_sum (f := fun m' : Fin 3 => ‖iteratedFDeriv ℝ m' (phiQ K d α (wQ K l (lieBasis N β))) 0‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ m)

theorem wQ_eq_zero (e : Link ℤ) (Y : Lie N) (he : e ∉ XB K) : wQ K e Y = 0 := by
  have h : ((e.1 - 0, e.2) : Link ℤ) ∉ XB K := by simpa using he
  simp [wQ, rv_eq_zero _ _ _ _ h]

theorem phiQ_zero (d : Dir) (α : LieIdx N) : phiQ K d α 0 = 0 := by
  funext x; simp [phiQ]

/-- **The coefficients of `Q'` decay uniformly in `X`** (11:162, 11:171 with the constants of 11:8). -/
theorem qPrime_unif : ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ X : Lie N, ‖X‖ = 1 → ∀ Qz,
    (qPrime K X).IsCovariantWith (M2.adCell X 1) (M2.adCell X K.b) Qz →
      ∀ z n i j, |Qz z n i j| ≤ C * Real.exp (-(a * pdist z 0)) := by
  have hb : 0 < K.b := by have := K.three_le_b; omega
  set ρ : ℝ := ((K.R₀ * K.b : ℕ) : ℝ)
  have hρ : 0 ≤ ρ := Nat.cast_nonneg _
  set V : ℝ := 3 * ρ + 2
  have hV : 1 ≤ V := by simp only [V]; linarith
  set C₀ : ℝ := MQ K * V ^ 2 * Real.exp (ρ + 1)
  have hC₀ : 0 ≤ C₀ := by have := MQ_nonneg K; positivity
  set nA : ℝ := (Fintype.card (CellIdx 1 N) : ℝ) ^ 2 * adB N
  have hnA : 0 ≤ nA := by have := adB_nonneg (N := N); positivity
  refine ⟨1 / 2, 3 * (1 + nA + nA * nA) * C₀ * powA 4 1, by norm_num,
    by have := powA_nonneg 4 one_pos; positivity, fun X hX Qz hQ z n i j => ?_⟩
  have h := coeff_unif hQ one_pos hC₀ (normA_adIdx_le X hX _ _) (fun m z a a' => ?_) z n i j
  · exact h
  rw [qPrime_row]
  by_cases he : a'.link z ∈ XB K
  · have hle := abs_taylorCoeff_line_le ((contDiffAt_phiQ K a.2.1 a.2.2
      (wQ K (a'.link z) (lieBasis N a'.2.2))).of_le (by exact_mod_cast (Nat.lt_succ_iff.1 m.isLt))) (vQ K X)
    have hv := norm_vQ_le K X hX
    have hvn : ‖vQ K X‖ ^ (m : ℕ) ≤ V ^ 2 := by
      calc ‖vQ K X‖ ^ (m : ℕ) ≤ V ^ (m : ℕ) := pow_le_pow_left₀ (norm_nonneg _) hv _
        _ ≤ V ^ 2 := pow_le_pow_right₀ hV (Nat.lt_succ_iff.1 m.isLt)
    have hM : ‖iteratedFDeriv ℝ (m : ℕ) (phiQ K a.2.1 a.2.2 (wQ K (a'.link z) (lieBasis N a'.2.2))) 0‖ ≤
        MQ K := by
      exact le_MQ K a.2.1 a.2.2 he a'.2.2 m
    have hd := pdist_cell_zero_ge K.b hb z a'
    have hp : (pdist (a'.link z).1 0 : ℝ) ≤ ρ := by simp only [ρ]; exact_mod_cast mem_XB_pdist K he
    have hexp : 1 ≤ Real.exp (ρ + 1) * Real.exp (-(1 * pdist z 0)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have hMQ := MQ_nonneg K
    calc |taylorCoeff m (fun t => phiQ K a.2.1 a.2.2 (wQ K (a'.link z) (lieBasis N a'.2.2)) (t • vQ K X))|
        ≤ MQ K * V ^ 2 := hle.trans (mul_le_mul hM hvn (by positivity) hMQ)
      _ = MQ K * V ^ 2 * 1 := by ring
      _ ≤ MQ K * V ^ 2 * (Real.exp (ρ + 1) * Real.exp (-(1 * pdist z 0))) := by gcongr
      _ = C₀ * Real.exp (-(1 * pdist z 0)) := by simp only [C₀]; ring
  · rw [wQ_eq_zero K _ _ he, phiQ_zero]
    simp only [Pi.zero_apply]
    rw [show (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) from rfl]
    have : taylorCoeff m (fun _ : ℝ => (0 : ℝ)) = 0 := by simp [taylorCoeff]
    rw [this, abs_zero]
    positivity

end Q

/-! ## `∇̃` -/

/-- The row `y = 0` of `∇̃` is the Taylor data of `gF`. -/
theorem gradTilde_row (b : ℕ) (X : Lie N) (n : Fin 3) (z : Pt ℤ) (a : CellIdx b N) (a' : FunIdx b N) :
    gradTilde b X n 0 z a a' = taylorCoeff n (fun t => gF b (thB b) X t 0 z a a') := by
  have : gradTilde b X = gradT b (linF_CovOps (thB b) X) := by
    unfold gradTilde
    congr 1
    funext t
    exact magTilde_eq_CovOps b X t
  rw [this, gradT_eq]

theorem abs_adSq_le (X : Lie N) (hX : ‖X‖ = 1) (α β : LieIdx N) :
    |(adMat X * adMat X) α β| ≤ Fintype.card (LieIdx N) * adB N ^ 2 := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ γ, |adMat X α γ * adMat X γ β| ≤ ∑ _γ : LieIdx N, adB N ^ 2 := by
        refine Finset.sum_le_sum fun γ _ => ?_
        rw [abs_mul, sq]
        exact mul_le_mul (adMat_unif X hX _ _) (adMat_unif X hX _ _) (abs_nonneg _) adB_nonneg
    _ = _ := by simp

/-- The Taylor data of `Ad(exp(twX))` are bounded uniformly in `‖X‖ = 1`, `|w| ≤ W`. -/
theorem abs_Ead_data (X : Lie N) (hX : ‖X‖ = 1) {w W : ℝ} (hw : |w| ≤ W) (α β : LieIdx N) (n : Fin 3) :
    |(![(1 : LieEnd N) α β, w * adMat X α β, w ^ 2 / 2 * (adMat X * adMat X) α β] : Fin 3 → ℝ) n| ≤
      1 + W * adB N + W ^ 2 * (Fintype.card (LieIdx N) * adB N ^ 2) := by
  have hW : 0 ≤ W := (abs_nonneg w).trans hw
  have hB := adB_nonneg (N := N)
  have hc : (0 : ℝ) ≤ Fintype.card (LieIdx N) * adB N ^ 2 := by positivity
  have h1 : |(1 : LieEnd N) α β| ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have h2 : |w * adMat X α β| ≤ W * adB N := by
    rw [abs_mul]; exact mul_le_mul hw (adMat_unif X hX _ _) (abs_nonneg _) hW
  have h3 : |w ^ 2 / 2 * (adMat X * adMat X) α β| ≤ W ^ 2 * (Fintype.card (LieIdx N) * adB N ^ 2) := by
    rw [abs_mul, abs_div, abs_two, abs_pow]
    have hw2 : |w| ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw 2
    have := abs_adSq_le X hX α β
    calc |w| ^ 2 / 2 * |(adMat X * adMat X) α β| ≤ W ^ 2 * |(adMat X * adMat X) α β| := by
          gcongr; linarith [sq_nonneg |w|]
      _ ≤ _ := by gcongr
  fin_cases n
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; nlinarith [mul_nonneg hW hB, mul_nonneg (sq_nonneg W) hc]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith [mul_nonneg (sq_nonneg W) hc]
  · simp only [Fin.reduceFinMk, Matrix.cons_val]; nlinarith [mul_nonneg hW hB]

theorem abs_const_data (x : ℝ) (n : Fin 3) : |(![x, 0, 0] : Fin 3 → ℝ) n| ≤ |x| := by
  fin_cases n <;> simp

/-- **The coefficients of `∇̃` decay uniformly in `X`** (range one, 11:162). -/
theorem gradTilde_unif (b : ℕ) (hb : 0 < b) : ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ X : Lie N, ‖X‖ = 1 → ∀ Gz,
    (gradTilde b X).IsCovariantWith (M2.adCell X b) (M2.adFun X b) Gz →
      ∀ z n i j, |Gz z n i j| ≤ C * Real.exp (-(a * pdist z 0)) := by
  set W : ℝ := 3 * b + 1
  have hW : 0 ≤ W := by positivity
  set GB : ℝ := 1 + W * adB N + W ^ 2 * (Fintype.card (LieIdx N) * adB N ^ 2) + 1
  have hGB : 0 ≤ GB := by have := adB_nonneg (N := N); positivity
  set C₀ : ℝ := GB * Real.exp 1
  have hC₀ : 0 ≤ C₀ := by positivity
  set nA : ℝ := (Fintype.card (CellIdx b N) : ℝ) ^ 2 * adB N
  have hnA : 0 ≤ nA := by have := adB_nonneg (N := N); positivity
  refine ⟨1 / 2, 3 * (1 + nA + nA * nA) * C₀ * powA 4 1, by norm_num,
    by have := powA_nonneg 4 one_pos; positivity, fun X hX Gz hG z n i j => ?_⟩
  refine coeff_unif hG one_pos hC₀ (normA_adIdx_le X hX _ _) (fun m z a a' => ?_) z n i j
  rw [gradTilde_row]
  by_cases hz : 1 < pdist z 0
  · have : (fun t => gF b (thB b) X t 0 z a a') = fun _ => 0 := funext fun t => gF_range b _ X t z hz a a'
    rw [this]
    have h0 : taylorCoeff m (fun _ : ℝ => (0 : ℝ)) = 0 := by simp [taylorCoeff]
    rw [h0, abs_zero]
    positivity
  · have hw : |thB b (a.link 0)| ≤ W := by
      refine (abs_thB_le b hb _).trans ?_
      have : |(((a.link 0).1 0 : ℤ) : ℝ)| ≤ b := by
        simp only [CellIdx.link, Pi.zero_apply, mul_zero, zero_add, Int.cast_natCast]
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast (a.1 0).isLt.le
      simp only [W]; linarith
    have hE := abs_Ead_data X hX hw a.2.2 a'.2 m
    have hbd : |taylorCoeff m (fun t => gF b (thB b) X t 0 z a a')| ≤ GB := by
      have hEd := TD_Ead X (thB b (a.link 0)) a.2.2 a'.2
      have h1 := TD.const ((1 : LieEnd N) a.2.2 a'.2)
      have h0 := TD.const (0 : ℝ)
      have hone : |(1 : LieEnd N) a.2.2 a'.2| ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
      have c1 := abs_const_data ((1 : LieEnd N) a.2.2 a'.2) m
      have c0 := abs_const_data (0 : ℝ) m
      rw [abs_zero] at c0
      unfold gF
      split_ifs
      · rw [(hEd.sub h1).taylor m, Pi.sub_apply]
        refine (abs_sub _ _).trans ?_; simp only [GB]; linarith
      · rw [(hEd.sub h0).taylor m, Pi.sub_apply]
        refine (abs_sub _ _).trans ?_; simp only [GB]; linarith
      · rw [(h0.sub h1).taylor m, Pi.sub_apply]
        refine (abs_sub _ _).trans ?_
        have : 0 ≤ W * adB N + W ^ 2 * (Fintype.card (LieIdx N) * adB N ^ 2) := by
          have := adB_nonneg (N := N); positivity
        simp only [GB]; linarith
      · rw [(h0.sub h0).taylor m, Pi.sub_apply]
        refine (abs_sub _ _).trans ?_
        have : 0 ≤ W * adB N + W ^ 2 * (Fintype.card (LieIdx N) * adB N ^ 2) := by
          have := adB_nonneg (N := N); positivity
        simp only [GB]; linarith
    have hp : (pdist z 0 : ℝ) ≤ 1 := by exact_mod_cast not_lt.1 hz
    have hexp : 1 ≤ Real.exp 1 * Real.exp (-(1 * pdist z 0)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc |taylorCoeff m (fun t => gF b (thB b) X t 0 z a a')| ≤ GB * 1 := by rw [mul_one]; exact hbd
      _ ≤ GB * (Real.exp 1 * Real.exp (-(1 * pdist z 0))) := by gcongr
      _ = C₀ * Real.exp (-(1 * pdist z 0)) := by simp only [C₀]; ring

end YMFlow.M2.Proofs.BlockSymbols
