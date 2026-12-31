module

public import YMFlow.M3.Proofs.Vertex.Sym
public import YMFlow.Lib.Majorant.Majorant02

/-!
# l.vertex, helper: the bound of the 2-jet of `t ↦ Φ'''_e(t)`, uniform in the base point

`Φ'''_e(t)Y = Σ_r Π_b ⟨u_{r_b}, Ex(tκ_b)Y_b⟩ Σ_p hT_p(t)` (`Phi3_expand`). The transports are orthogonal and `κ_b = O((1+d)²)` if
the three links are in the term `p` and `(e 0).1 = 0`; so the coefficients of `s⁰, s¹, s²` of `Φ'''_e(t₀+s)` are bounded by
`C|Y₀||Y₁||Y₂| Σ_p 1[e ⊂ p](1+d)¹⁷(‖a‖_{C³}+‖a‖_{C⁴}+‖a‖_{C⁵})`, uniformly in `t₀` and in the unit vector `X` (`jet_bound`).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M3.Proofs.Vertex

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## A uniform bound of `ad_X` -/

theorem continuous_adMat : Continuous (fun X : Lie N => adMat X) := by
  refine continuous_pi fun α => continuous_pi fun β => ?_
  have e : (fun X : Lie N => adMat X α β) =
      fun X => inner ℝ (lieBasis N α) (Lib.SUChart.skewL N (Lib.SUChart.iota N X * (lieBasis N β).mat - (lieBasis N β).mat * Lib.SUChart.iota N X)) := by
    funext X; simp only [adMat, Lib.SUChart.adLie_eq]; rfl
  rw [e]
  fun_prop

theorem exists_cA_le (N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ X : Lie N, ‖X‖ = 1 → Lib.Taylor.cA (adMat X) ≤ A := by
  haveI : ProperSpace (Lie N) := FiniteDimensional.proper_real (Lie N)
  have hc : Continuous fun X : Lie N => Lib.Taylor.cA (adMat X) := by
    have h : ∀ (a : ℕ) (β γ : LieIdx N), Continuous fun X : Lie N => (adMat X ^ a) β γ := fun a β γ =>
      (Lib.Taylor.entL β γ).continuous.comp ((continuous_adMat (N := N)).pow a)
    unfold Lib.Taylor.cA
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun β _ => continuous_finsetSum _ fun γ _ =>
      (h a β γ).abs
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Lie N) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max A 0, le_max_right _ _, fun X hX => ?_⟩
  exact (le_abs_self _).trans ((hA X (by simp [hX])).trans (le_max_left _ _))

/-! ## The expansion -/

/-- The coefficient of the transports from `x_b` to the centre. -/
def kap3 (e : Fin 3 → Link ℤ) (b : Fin 3) : ℝ :=
  Lib.Misc.kU (ptR (e b).1) (midpt (e b)) + Lib.Misc.kU (midpt (e b)) (centre3 e)

/-- `⟨u_β, Ex(tκ_b)Y_b⟩`. -/
def cf3 (X : Lie N) (e : Fin 3 → Link ℤ) (Y : Fin 3 → Lie N) (b : Fin 3) (β : LieIdx N) (t : ℝ) : ℝ :=
  inner ℝ (lieBasis N β) (matAct (Lib.SUChart.Ex X (kap3 e b * t)) (Y b))

/-- The directions `u_{r_b}` at `e_b`. -/
def wr3 (p : Pt ℤ × Finset (Link ℤ)) (e : Fin 3 → Link ℤ) (r : Fin 3 → LieIdx N) :
    Fin 3 → (shiftLinks p.1 p.2 → Lie N) :=
  fun i => Lib.Taylor.rawDir (shiftLinks p.1 p.2) (e i) (lieBasis N (r i))

theorem wrL_eq_wr3 (p : Pt ℤ × Finset (Link ℤ)) (e : Fin 3 → Link ℤ) (r : Fin 3 → LieIdx N) :
    Lib.Taylor.wrL p [(e 0, (0 : Lie N)), (e 1, 0), (e 2, 0)] r = wr3 p e r := by
  funext i
  fin_cases i <;> rfl

theorem norm_D_wr3_le (W : LocalTerms N c Cj) (X : Lie N) (p : Pt ℤ × Finset (Link ℤ)) (e : Fin 3 → Link ℤ)
    (r : Fin 3 → LieIdx N) (k : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ k (Lib.Taylor.hT W X p (wr3 p e r)) t‖ ≤ Lib.Taylor.vTa W X (e 0, 0) [(e 1, 0), (e 2, 0)] k p := by
  rw [← wrL_eq_wr3]
  exact Lib.Taylor.norm_D_hT_le W X p (e 0, 0) [(e 1, 0), (e 2, 0)] r k t

theorem summable_wr3 (W : LocalTerms N c Cj) (X : Lie N) (e : Fin 3 → Link ℤ) (r : Fin 3 → LieIdx N) (t : ℝ) :
    Summable fun p => Lib.Taylor.hT W X p (wr3 p e r) t := by
  refine Summable.of_norm_bounded (Lib.Taylor.summable_vTa W X (e 0, 0) [(e 1, 0), (e 2, 0)] 0) fun p => ?_
  have := norm_D_wr3_le W X p e r 0 t
  rwa [norm_iteratedFDeriv_zero] at this

theorem restr_transport (X : Lie N) (t : ℝ) (S : Finset (Link ℤ)) (e : Fin 3 → Link ℤ) (Y : Fin 3 → Lie N) (b : Fin 3) :
    Lib.Taylor.restr X t S (atLink (e b) (matAct (Upsilon X t (midpt (e b)) (centre3 e)) (Y b))) =
      ∑ β, cf3 X e Y b β t • Lib.Taylor.rawDir S (e b) (lieBasis N β) := by
  rw [← Lib.Taylor.rawDir_sum]
  have h : ∑ β, cf3 X e Y b β t • lieBasis N β = matAct (Lib.SUChart.Ex X (kap3 e b * t)) (Y b) := by
    simp only [cf3, (lieBasis N).sum_repr']
  rw [h]
  refine (Lib.Taylor.restr_atI X t S (e b) _).trans ?_
  funext f
  unfold Lib.Taylor.rawDir
  split_ifs
  · rw [← Lib.SUChart.matAct_mul, Lib.SUChart.Upsilon_eq_Ex, Lib.SUChart.Upsilon_eq_Ex, ← Lib.SUChart.Ex_add]
    congr 2
    simp only [kap3, Lib.Misc.kU]; ring
  · rfl

/-- **The expansion of `Φ'''`.** -/
theorem Phi3_expand (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e : Fin 3 → Link ℤ) (Y : Fin 3 → Lie N) :
    Phi3 W X t e Y = ∑ r : Fin 3 → LieIdx N, (∏ b, cf3 X e Y b (r b) t) * ∑' p, Lib.Taylor.hT W X p (wr3 p e r) t := by
  have h1 : ∀ p : Pt ℤ × Finset (Link ℤ), dirDeriv (Lib.Taylor.tTerm W X t p) 0 e
      (fun b => matAct (Upsilon X t (midpt (e b)) (centre3 e)) (Y b)) =
      ∑ r : Fin 3 → LieIdx N, (∏ b, cf3 X e Y b (r b) t) * Lib.Taylor.hT W X p (wr3 p e r) t := by
    intro p
    rw [Lib.Taylor.dirDeriv_tTerm]
    simp only [restr_transport]
    rw [ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  refine (tsum_congr h1).trans ?_
  rw [Summable.tsum_finsetSum fun r _ => (summable_wr3 W X e r t).mul_left _]
  exact Finset.sum_congr rfl fun r _ => tsum_mul_left

theorem cf3_eq (X : Lie N) (e : Fin 3 → Link ℤ) (Y : Fin 3 → Lie N) (b : Fin 3) (β : LieIdx N) (t₀ s : ℝ) :
    cf3 X e Y b β (t₀ + s) = ∑ γ, Lib.SUChart.ex (adMat X) (kap3 e b * s) β γ *
      inner ℝ (lieBasis N γ) (matAct (Lib.SUChart.Ex X (kap3 e b * t₀)) (Y b)) := by
  rw [cf3, mul_add, add_comm, Lib.SUChart.Ex_add, Lib.SUChart.matAct_mul, Lib.SUChart.inner_basis_matAct]
  rfl

theorem contDiff_cf3 (X : Lie N) (e : Fin 3 → Link ℤ) (Y : Fin 3 → Lie N) (b : Fin 3) (β : LieIdx N) :
    ContDiff ℝ 2 (cf3 X e Y b β) := by
  have h : cf3 X e Y b β = fun s => ∑ γ, Lib.SUChart.ex (adMat X) (kap3 e b * s) β γ *
      inner ℝ (lieBasis N γ) (matAct (Lib.SUChart.Ex X (kap3 e b * 0)) (Y b)) := by
    funext s; rw [← cf3_eq, zero_add]
  rw [h]
  exact ContDiff.sum fun γ _ => (Lib.Taylor.contDiff_ex_entry _ _ β γ).mul contDiff_const

theorem contDiff_wr3 (W : LocalTerms N c Cj) (X : Lie N) (e : Fin 3 → Link ℤ) (r : Fin 3 → LieIdx N) :
    ContDiff ℝ 2 fun t => ∑' p, Lib.Taylor.hT W X p (wr3 p e r) t := by
  have h := Lib.Taylor.contDiff_tsum_hT W X (e 0, 0) [(e 1, 0), (e 2, 0)] r 2
  have h2 : (fun t => ∑' p, Lib.Taylor.hT W X p (Lib.Taylor.wrL p [(e 0, (0 : Lie N)), (e 1, 0), (e 2, 0)] r) t) =
      fun t => ∑' p, Lib.Taylor.hT W X p (wr3 p e r) t := by
    funext t; exact tsum_congr fun p => by rw [← wrL_eq_wr3]
  rw [← h2]; exact h

theorem contDiff_Phi3 (W : LocalTerms N c Cj) (X : Lie N) (e : Fin 3 → Link ℤ) (Y : Fin 3 → Lie N) :
    ContDiff ℝ 2 fun t => Phi3 W X t e Y := by
  simp only [Phi3_expand]
  exact ContDiff.sum fun r _ => (contDiff_prod fun b _ => contDiff_cf3 X e Y b (r b)).mul (contDiff_wr3 W X e r)

/-! ## Bounds of the factors -/

theorem norm_matAct_Ex (X : Lie N) (r : ℝ) (Z : Lie N) : ‖matAct (Lib.SUChart.Ex X r) Z‖ = ‖Z‖ := by
  rw [← Lib.SUChart.adSU_expSU_eq, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner (F := Lie N) Z, Lib.SUChart.ad_inner]

theorem t3n_cf3_le (X : Lie N) (e : Fin 3 → Link ℤ) (Y : Fin 3 → Lie N) (b : Fin 3) (β : LieIdx N) (t₀ : ℝ) :
    Lib.Taylor.t3n (Lib.Taylor.tay fun s => cf3 X e Y b β (t₀ + s)) ≤
      3 * (1 + |kap3 e b|) ^ 2 * Lib.Taylor.cA (adMat X) * (Fintype.card (LieIdx N) * ‖Y b‖) := by
  simp only [cf3_eq]
  refine (Lib.Taylor.t3n_tay_ex_sum _ _ β _).trans ?_
  have hA := Lib.Taylor.cA_nonneg (adMat X)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun γ _ => ?_
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(lieBasis N).norm_eq_one, one_mul, norm_matAct_Ex]

theorem t3n_wr3_le (W : LocalTerms N c Cj) (X : Lie N) (e : Fin 3 → Link ℤ) (r : Fin 3 → LieIdx N) (t₀ : ℝ) :
    Lib.Taylor.t3n (Lib.Taylor.tay fun s => ∑' p, Lib.Taylor.hT W X p (wr3 p e r) (t₀ + s)) ≤
      ∑' p, ∑ k ∈ Finset.range 3, Lib.Taylor.vTa W X (e 0, 0) [(e 1, 0), (e 2, 0)] k p := by
  set v := fun k => Lib.Taylor.vTa W X (e 0, 0) [(e 1, 0), (e 2, 0)] k
  have hv : ∀ k, Summable (v k) := fun k => Lib.Taylor.summable_vTa W X _ _ k
  have hb : ∀ k p s, ‖iteratedFDeriv ℝ k (fun s => Lib.Taylor.hT W X p (wr3 p e r) (t₀ + s)) s‖ ≤ v k p := by
    intro k p s
    rw [iteratedFDeriv_comp_add_left]
    exact norm_D_wr3_le W X p e r k _
  have key : ∀ n : ℕ, n ≤ 2 → |taylorCoeff n (fun s => ∑' p, Lib.Taylor.hT W X p (wr3 p e r) (t₀ + s))| ≤ ∑' p, v n p := by
    intro n hn
    obtain ⟨e1, hs⟩ := Lib.Taylor.taylorCoeff_tsum_Ward (fun p s => Lib.Taylor.hT W X p (wr3 p e r) (t₀ + s)) v
      (fun p => (Lib.Taylor.contDiff_hT W X p _ 2).comp (contDiff_const.add contDiff_id)) (fun k _ => hv k)
      (fun k p t _ => hb k p t) n hn
    rw [e1, ← Real.norm_eq_abs]
    exact tsum_of_norm_bounded (hv n).hasSum fun p => by
      rw [Real.norm_eq_abs]; exact (Lib.Taylor.abs_taylorCoeff_le_norm _ n).trans (hb n p 0)
  rw [Summable.tsum_finsetSum fun k _ => hv k]
  have k0 := key 0 (by norm_num); have k1 := key 1 (by norm_num); have k2 := key 2 (by norm_num)
  unfold Lib.Taylor.t3n Lib.Taylor.tay
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Finset.sum_range_succ, Finset.sum_range_zero]
  linarith

/-! ## Positions -/

theorem abs_midpt_le {f : Link ℤ} {k : Dir} {M : ℝ} (h : |(f.1 k : ℝ)| ≤ M) : |midpt f k| ≤ M + 1 := by
  have h0 : |midpt f k - (f.1 k : ℝ)| ≤ 1 / 2 := by
    simp only [midpt, ptR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [Pi.single_apply]; split_ifs <;> norm_num
  have e : midpt f k = (f.1 k : ℝ) + (midpt f k - (f.1 k : ℝ)) := by ring
  rw [e]
  linarith [abs_add_le (f.1 k : ℝ) (midpt f k - (f.1 k : ℝ))]

theorem abs_centre3_le {e : Fin 3 → Link ℤ} {k : Dir} {M : ℝ} (h : ∀ b, |midpt (e b) k| ≤ M) : |centre3 e k| ≤ M := by
  have e1 : centre3 e k = (1 / 3) * (midpt (e 0) k + midpt (e 1) k + midpt (e 2) k) := by
    simp [centre3, Fin.sum_univ_three]
  rw [e1, abs_mul]
  have h1 := abs_add_le (midpt (e 0) k + midpt (e 1) k) (midpt (e 2) k)
  have h2 := abs_add_le (midpt (e 0) k) (midpt (e 1) k)
  have h3 := h 0; have h4 := h 1; have h5 := h 2
  rw [show |(1 / 3 : ℝ)| = 1 / 3 by norm_num]
  linarith

theorem abs_kU_le_sq {x y : Dir → ℝ} {R : ℝ} (hx : ∀ k, |x k| ≤ R) (hy : ∀ k, |y k| ≤ R) : |Lib.Misc.kU x y| ≤ 2 * R ^ 2 := by
  unfold Lib.Misc.kU
  rw [abs_mul, abs_mul]
  have h1 := (abs_add_le (x 0) (y 0)).trans (add_le_add (hx 0) (hy 0))
  have h2 := (abs_sub (y 1) (x 1)).trans (add_le_add (hy 1) (hx 1))
  have hR : 0 ≤ R := (abs_nonneg _).trans (hx 0)
  rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
  nlinarith

theorem kap3_le {p : Pt ℤ × Finset (Link ℤ)} {e : Fin 3 → Link ℤ} (h0 : (e 0).1 = 0)
    (h : ∀ b, e b ∈ shiftLinks p.1 p.2) (b : Fin 3) :
    3 * (1 + |kap3 e b|) ^ 2 ≤ 1200 * (1 + (dOrigin p.2 : ℝ)) ^ 4 := by
  set d : ℝ := (dOrigin p.2 : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hx : ∀ b k, |((e b).1 k : ℝ)| ≤ 2 * d := fun b k => by
    have := Lib.Majorant.abs_coord_le_of_mem (h 0) (h b) k
    simpa [h0] using this
  have hm : ∀ b k, |midpt (e b) k| ≤ 2 * d + 1 := fun b k => abs_midpt_le (hx b k)
  have hc : ∀ k, |centre3 e k| ≤ 2 * d + 1 := fun k => abs_centre3_le fun b => hm b k
  have h1 := abs_kU_le_sq (x := ptR (e b).1) (y := midpt (e b)) (R := 2 * d + 1)
    (fun k => (hx b k).trans (by linarith)) (hm b)
  have h2 := abs_kU_le_sq (hm b) hc
  have h3 : |kap3 e b| ≤ 4 * (2 * d + 1) ^ 2 := by
    unfold kap3; linarith [abs_add_le (Lib.Misc.kU (ptR (e b).1) (midpt (e b))) (Lib.Misc.kU (midpt (e b)) (centre3 e))]
  have h4 : 1 + |kap3 e b| ≤ 20 * (1 + d) ^ 2 := by nlinarith
  calc 3 * (1 + |kap3 e b|) ^ 2 ≤ 3 * (20 * (1 + d) ^ 2) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h4 2; linarith
    _ = 1200 * (1 + d) ^ 4 := by ring

/-! ## The bound -/

/-- `(1+d)¹⁷(‖a_X‖_{C³}+‖a_X‖_{C⁴}+‖a_X‖_{C⁵})`. -/
def gW (W : LocalTerms N c Cj) (S : Finset (Link ℤ)) : ℝ :=
  (1 + (dOrigin S : ℝ)) ^ 17 * ∑ k ∈ Finset.range 3, (cNorm (W.a S) S (k + 3)).toReal

theorem gW_nonneg (W : LocalTerms N c Cj) (S : Finset (Link ℤ)) : 0 ≤ gW W S :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

open Classical in
/-- `gW` restricted to the terms which contain the three links. -/
def allG (W : LocalTerms N c Cj) (e : Fin 3 → Link ℤ) (p : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  if ∀ b, e b ∈ shiftLinks p.1 p.2 then gW W p.2 else 0

theorem allG_nonneg (W : LocalTerms N c Cj) (e : Fin 3 → Link ℤ) (p : Pt ℤ × Finset (Link ℤ)) : 0 ≤ allG W e p := by
  unfold allG; split_ifs
  · exact gW_nonneg W _
  · exact le_rfl

/-- The constants of the derivatives. -/
def cV (N : ℕ) : ℝ := ∑ k ∈ Finset.range 3, ((k + 3).factorial : ℝ) * (Lib.Taylor.MLg N (k + 3) * 3) ^ (k + 3)

theorem cV_term_nonneg (N k : ℕ) : 0 ≤ ((k + 3).factorial : ℝ) * (Lib.Taylor.MLg N (k + 3) * 3) ^ (k + 3) := by
  have := Lib.Taylor.one_le_MLg N (k + 3); positivity

theorem vTa_le_three (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ = 1) {e : Fin 3 → Link ℤ} (h0 : (e 0).1 = 0)
    {p : Pt ℤ × Finset (Link ℤ)} {k : ℕ} (hk : k ∈ Finset.range 3) :
    Lib.Taylor.vTa W X (e 0, 0) [(e 1, 0), (e 2, 0)] k p ≤
      cV N * ((1 + (dOrigin p.2 : ℝ)) ^ 5 * (cNorm (W.a p.2) p.2 (k + 3)).toReal) := by
  have hc0 : 0 ≤ (cNorm (W.a p.2) p.2 (k + 3)).toReal := ENNReal.toReal_nonneg
  have hcV : ((k + 3).factorial : ℝ) * (Lib.Taylor.MLg N (k + 3) * 3) ^ (k + 3) ≤ cV N :=
    Finset.single_le_sum (f := fun k => ((k + 3).factorial : ℝ) * (Lib.Taylor.MLg N (k + 3) * 3) ^ (k + 3))
      (fun k _ => cV_term_nonneg N k) hk
  have hpos := cV_term_nonneg N k
  refine (Lib.Taylor.vTa_le W X _ _ k p).trans ?_
  show Lib.Taylor.vT_Ward W X (e 0, 0) 3 k p ≤ _
  have e3 : (1 + |((e 0).1 0 : ℝ)| * ‖X‖) * (1 + 2 * ‖X‖) = 3 := by simp [h0, hX]; norm_num
  unfold Lib.Taylor.vT_Ward
  simp only [e3]
  refine mul_le_mul hcV ?_ ?_ (hpos.trans hcV)
  · split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ hc0
      have : k < 3 := Finset.mem_range.1 hk
      exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg (dOrigin p.2) : (0 : ℝ) ≤ _)]) (by omega)
    · positivity
  · split_ifs <;> positivity

theorem allIn_iff (e : Fin 3 → Link ℤ) (p : Pt ℤ × Finset (Link ℤ)) :
    Lib.Taylor.AllIn [(e 0, (0 : Lie N)), (e 1, 0), (e 2, 0)] p ↔ ∀ b, e b ∈ shiftLinks p.1 p.2 := by
  constructor
  · intro h b
    have h0 := h ⟨0, by simp⟩; have h1 := h ⟨1, by simp⟩; have h2 := h ⟨2, by simp⟩
    fin_cases b
    exacts [h0, h1, h2]
  · intro h (i : Fin 3)
    fin_cases i
    exacts [h 0, h 1, h 2]

theorem allG_summable (W : LocalTerms N c Cj) (e : Fin 3 → Link ℤ) : Summable fun p => allG W e p := by
  have hgs : Summable fun p : Pt ℤ × Finset (Link ℤ) =>
      ∑ k ∈ Finset.range 3, (if e 0 ∈ shiftLinks p.1 p.2 then (1 + (dOrigin p.2 : ℝ)) ^ 17 *
        (cNorm (W.a p.2) p.2 (k + 3)).toReal else 0) :=
    summable_sum fun k _ => Lib.Taylor.summable_mem_pow_cNorm W (e 0) 17 (k + 3)
  refine Summable.of_nonneg_of_le (allG_nonneg W e) (fun p => ?_) hgs
  unfold allG
  split_ifs with h1 h2 h2
  · rw [gW, Finset.mul_sum]
  · exact absurd (h1 0) h2
  · exact Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg
  · simp

/-- The product bound of the 2-jet before the sum over the terms. -/
theorem jet_base (W : LocalTerms N c Cj) (X : Lie N) (e : Fin 3 → Link ℤ) (Y : Fin 3 → Lie N) (t₀ : ℝ) :
    Lib.Taylor.t3n (Lib.Taylor.tay fun s => Phi3 W X (t₀ + s) e Y) ≤ (Fintype.card (Fin 3 → LieIdx N) : ℝ) *
      ((∏ b, (3 * (1 + |kap3 e b|) ^ 2 * Lib.Taylor.cA (adMat X) * ((Fintype.card (LieIdx N) : ℝ) * ‖Y b‖))) *
        ∑' p, ∑ k ∈ Finset.range 3, Lib.Taylor.vTa W X (e 0, 0) [(e 1, 0), (e 2, 0)] k p) := by
  have hcA := Lib.Taylor.cA_nonneg (adMat X)
  have hQ0 : 0 ≤ ∏ b, (3 * (1 + |kap3 e b|) ^ 2 * Lib.Taylor.cA (adMat X) * ((Fintype.card (LieIdx N) : ℝ) * ‖Y b‖)) :=
    Finset.prod_nonneg fun b _ => by positivity
  simp only [Phi3_expand]
  have hadd : ContDiff ℝ 2 fun s : ℝ => t₀ + s := contDiff_const.add contDiff_id
  have hP : ∀ r : Fin 3 → LieIdx N, ContDiff ℝ 2 fun s => ∏ b, cf3 X e Y b (r b) (t₀ + s) := fun r =>
    contDiff_prod fun b _ => (contDiff_cf3 X e Y b (r b)).comp hadd
  have hS : ∀ r : Fin 3 → LieIdx N, ContDiff ℝ 2 fun s => ∑' p, Lib.Taylor.hT W X p (wr3 p e r) (t₀ + s) := fun r =>
    (contDiff_wr3 W X e r).comp hadd
  rw [Lib.Taylor.tay_sum _ _ fun r => ((hP r).mul (hS r)).contDiffAt]
  refine (Lib.Taylor.t3n_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun r _ => ?_
  refine (Lib.Taylor.t3n_tay_mul_le (hP r).contDiffAt (hS r).contDiffAt).trans ?_
  refine mul_le_mul ?_ (t3n_wr3_le W X e r t₀) (Lib.Taylor.t3n_nonneg _) hQ0
  refine (Lib.Taylor.t3n_tay_prod _ _ fun b => (contDiff_cf3 X e Y b (r b)).comp hadd).trans ?_
  exact Finset.prod_le_prod (fun b _ => Lib.Taylor.t3n_nonneg _) fun b _ => t3n_cf3_le X e Y b (r b) t₀

/-- **The bound of the 2-jet of `Φ'''_e`**, uniform in the base point `t₀` and in `X`. -/
theorem jet_bound (W : LocalTerms N c Cj) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ X : Lie N, ‖X‖ = 1 → ∀ e : Fin 3 → Link ℤ,
    (e 0).1 = 0 → ∀ (Y : Fin 3 → Lie N) (t₀ : ℝ),
    Lib.Taylor.t3n (Lib.Taylor.tay fun s => Phi3 W X (t₀ + s) e Y) ≤ C₁ * (‖Y 0‖ * ‖Y 1‖ * ‖Y 2‖) * ∑' p, allG W e p := by
  obtain ⟨A, hA0, hA⟩ := exists_cA_le N
  set n : ℝ := (Fintype.card (LieIdx N) : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hcV : 0 ≤ cV N := Finset.sum_nonneg fun k _ => cV_term_nonneg N k
  refine ⟨(Fintype.card (Fin 3 → LieIdx N) : ℝ) * ((1200 * A * n) ^ 3 * cV N), by positivity, ?_⟩
  intro X hX e h0 Y t₀
  set v := fun p => ∑ k ∈ Finset.range 3, Lib.Taylor.vTa W X (e 0, 0) [(e 1, 0), (e 2, 0)] k p
  have hvs : Summable v := summable_sum fun k _ => Lib.Taylor.summable_vTa W X _ _ k
  have hv0 : ∀ p, 0 ≤ v p := fun p => Finset.sum_nonneg fun k _ => Lib.Taylor.vTa_nonneg W X _ _ k p
  set Q := ∏ b, (3 * (1 + |kap3 e b|) ^ 2 * Lib.Taylor.cA (adMat X) * (n * ‖Y b‖))
  have hcA := Lib.Taylor.cA_nonneg (adMat X)
  set yy := ‖Y 0‖ * ‖Y 1‖ * ‖Y 2‖
  have hyy : 0 ≤ yy := by positivity
  have hterm : ∀ p, Q * v p ≤ ((1200 * A * n) ^ 3 * cV N * yy) * allG W e p := by
    intro p
    by_cases hp : ∀ b, e b ∈ shiftLinks p.1 p.2
    · set d : ℝ := (dOrigin p.2 : ℝ)
      have hd : 0 ≤ d := Nat.cast_nonneg _
      have hQ : Q ≤ ∏ b, ((1200 * A * n) * (1 + d) ^ 4 * ‖Y b‖) := by
        refine Finset.prod_le_prod (fun b _ => by positivity) fun b _ => ?_
        have h1 := kap3_le h0 hp b
        have h2 := mul_le_mul h1 (hA X hX) hcA (by positivity)
        calc _ ≤ 1200 * (1 + d) ^ 4 * A * (n * ‖Y b‖) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := by ring
      have hv : v p ≤ cV N * ((1 + d) ^ 5 * ∑ k ∈ Finset.range 3, (cNorm (W.a p.2) p.2 (k + 3)).toReal) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk => vTa_le_three W hX h0 hk
      refine (mul_le_mul hQ hv (hv0 p) (Finset.prod_nonneg fun b _ => by positivity)).trans (le_of_eq ?_)
      rw [allG, if_pos hp, Fin.prod_univ_three, gW]
      simp only [yy]; ring
    · have hz : v p = 0 := Finset.sum_eq_zero fun k _ => by
        unfold Lib.Taylor.vTa; rw [if_neg fun h => hp ((allIn_iff e p).1 h)]
      rw [hz, mul_zero, allG, if_neg hp, mul_zero]
  refine (jet_base W X e Y t₀).trans ?_
  have h2 : Q * ∑' p, v p ≤ ((1200 * A * n) ^ 3 * cV N * yy) * ∑' p, allG W e p := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hterm (hvs.mul_left _) ((allG_summable W e).mul_left _)
  refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  ring

end YMFlow.M3.Proofs.Vertex
