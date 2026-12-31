module

public import YMFlow.M2.Proofs.Curls.FormCh
public import YMFlow.Paper.Defs.S6
import YMFlow.Lib.Taylor.Taylor11

/-!
# l.curls, degree two: the bound on the symbol makes the first moments vanish

If `|F̂(k,-k)| ≤ C|k|²` for small `k` and `‖F‖_ν < ∞`, then `Σ_z z_b F((0,a),(z,j))[Xs] = 0`: with
`g(z) = F((0,a),(z,j))[Xs]`, the imaginary part of `F̂(t e_b, -t e_b)` on the basis vectors `e_a, e_j` is
`-Σ_z g(z) sin(t z_b)`, which is `-t Σ_z z_b g(z) + O(t²)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Curls

open YMFlow

variable {N : ℕ}

theorem sin_sub_le (x : ℝ) : |Real.sin x - x| ≤ 2 * x ^ 2 := by
  by_cases hx : |x| ≤ 1
  · have h1 := Real.sin_bound hx
    have hx2 := sq_nonneg x
    have h2 : |x| ^ 5 / 100 ≤ x ^ 2 / 2 := by
      have : |x| ^ 5 ≤ |x| ^ 2 := pow_le_pow_of_le_one (abs_nonneg x) hx (by norm_num)
      rw [sq_abs] at this; linarith
    have h3 : |x ^ 3 / 6| ≤ x ^ 2 / 2 := by
      rw [abs_div, abs_pow]
      have : |x| ^ 3 ≤ |x| ^ 2 := pow_le_pow_of_le_one (abs_nonneg x) hx (by norm_num)
      have h6 : |(6 : ℝ)| = 6 := by norm_num
      rw [sq_abs] at this; rw [h6]; linarith
    calc |Real.sin x - x| = |(Real.sin x - (x - x ^ 3 / 6)) - x ^ 3 / 6| := by ring_nf
      _ ≤ |Real.sin x - (x - x ^ 3 / 6)| + |x ^ 3 / 6| := abs_sub _ _
      _ ≤ 2 * x ^ 2 := by nlinarith [sq_nonneg x]
  · push Not at hx
    have h1 := Real.abs_sin_le_one x
    have h2 : |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    calc |Real.sin x - x| ≤ |Real.sin x| + |x| := abs_sub _ _
      _ ≤ 2 * x ^ 2 := by nlinarith

/-- The row `z ↦ F((0,a),(z,j))` decays exponentially. -/
theorem summable_row {F : Form N 2} {ν : ℝ} (hν : 0 ≤ ν) (hfin : F.wnorm ν ≠ ⊤) (a j : Dir) :
    Summable fun z : Pt ℤ => Real.exp (ν * pdist (0 : Pt ℤ) z) * ‖F ![((0 : Pt ℤ), a), (z, j)]‖ := by
  refine Summable.of_enorm (ne_top_of_le_ne_top hfin ?_)
  let emb : Pt ℤ → {es : Fin 2 → Link ℤ // es 0 = ((0 : Pt ℤ), a)} :=
    fun z => ⟨![((0 : Pt ℤ), a), (z, j)], by simp⟩
  have hemb : Function.Injective emb := fun z z' h => by
    have := congrArg (fun es : {es : Fin 2 → Link ℤ // es 0 = ((0 : Pt ℤ), a)} => (es.1 1).1) h
    simpa [emb] using this
  let G : {es : Fin 2 → Link ℤ // es 0 = ((0 : Pt ℤ), a)} → ℝ≥0∞ :=
    fun es => ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)
  have hpt : ∀ z : Pt ℤ, ‖Real.exp (ν * pdist (0 : Pt ℤ) z) * ‖F ![((0 : Pt ℤ), a), (z, j)]‖‖ₑ ≤
      G (emb z) := by
    intro z
    rw [Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      (le_of_eq (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg (F ![((0 : Pt ℤ), a), (z, j)]))))
    refine mul_le_mul_of_nonneg_left ?_ hν
    have : ldist (![((0 : Pt ℤ), a), (z, j)] 0) (![((0 : Pt ℤ), a), (z, j)] 1) ≤
        tupleDiam ![((0 : Pt ℤ), a), (z, j)] :=
      Finset.le_sup (f := fun st : Fin 2 × Fin 2 => ldist (![((0 : Pt ℤ), a), (z, j)] st.1)
        (![((0 : Pt ℤ), a), (z, j)] st.2)) (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))
    exact_mod_cast this
  refine (ENNReal.tsum_le_tsum hpt).trans ((ENNReal.tsum_comp_le_tsum_of_injective hemb G).trans ?_)
  unfold Form.wnorm
  exact le_iSup₂ (f := fun (e : Link ℤ) (i : Fin 2) =>
    ∑' es : {es : Fin 2 → Link ℤ // es i = e},
      ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)) ((0 : Pt ℤ), a) 0

theorem abs_row_le (F : Form N 2) (a j : Dir) (Xs : Fin 2 → Lie N) (z : Pt ℤ) :
    |F ![((0 : Pt ℤ), a), (z, j)] Xs| ≤ ‖F ![((0 : Pt ℤ), a), (z, j)]‖ * ∏ s, ‖Xs s‖ := by
  have := (F ![((0 : Pt ℤ), a), (z, j)]).le_opNorm Xs
  rwa [Real.norm_eq_abs] at this

theorem sq_le_exp {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 4 / ν ^ 2 * Real.exp (ν * x) := by
  have h1 := Real.add_one_le_exp (ν * x / 2)
  have h2 : (ν * x / 2) ^ 2 ≤ Real.exp (ν * x / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [← Real.exp_nat_mul] at h2
  have h3 : ((2 : ℕ) : ℝ) * (ν * x / 2) = ν * x := by push_cast; ring
  rw [h3] at h2
  have h4 : x ^ 2 = 4 / ν ^ 2 * (ν * x / 2) ^ 2 := by field_simp; ring
  rw [h4]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem summable_of_le_row {F : Form N 2} {ν : ℝ} (hν : 0 < ν) (hfin : F.wnorm ν ≠ ⊤) (a j : Dir)
    (c : ℝ) (f : Pt ℤ → ℝ) (hf0 : ∀ z, 0 ≤ f z)
    (hf : ∀ z, f z ≤ c * (Real.exp (ν * pdist (0 : Pt ℤ) z) * ‖F ![((0 : Pt ℤ), a), (z, j)]‖)) :
    Summable f :=
  Summable.of_nonneg_of_le hf0 hf ((summable_row hν.le hfin a j).mul_left c)

/-- The three moments of a row are summable. -/
theorem summable_moments {F : Form N 2} {ν : ℝ} (hν : 0 < ν) (hfin : F.wnorm ν ≠ ⊤) (a j b : Dir)
    (Xs : Fin 2 → Lie N) :
    Summable (fun z : Pt ℤ => |F ![((0 : Pt ℤ), a), (z, j)] Xs|) ∧
    Summable (fun z : Pt ℤ => |((z b : ℤ) : ℝ)| * |F ![((0 : Pt ℤ), a), (z, j)] Xs|) ∧
    Summable (fun z : Pt ℤ => ((z b : ℤ) : ℝ) ^ 2 * |F ![((0 : Pt ℤ), a), (z, j)] Xs|) := by
  set K := ∏ s, ‖Xs s‖
  have hK : 0 ≤ K := Finset.prod_nonneg fun s _ => norm_nonneg _
  have hd : ∀ z : Pt ℤ, (0 : ℝ) ≤ (pdist (0 : Pt ℤ) z : ℝ) := fun z => Nat.cast_nonneg _
  have hE : ∀ z : Pt ℤ, 1 ≤ Real.exp (ν * pdist (0 : Pt ℤ) z) :=
    fun z => Real.one_le_exp (mul_nonneg hν.le (hd z))
  have hg := abs_row_le F a j Xs
  have hn : ∀ z : Pt ℤ, 0 ≤ ‖F ![((0 : Pt ℤ), a), (z, j)]‖ := fun z => (F _).opNorm_nonneg
  refine ⟨summable_of_le_row hν hfin a j K _ (fun z => abs_nonneg _) fun z => ?_,
    summable_of_le_row hν hfin a j (K / ν) _ (fun z => by positivity) fun z => ?_,
    summable_of_le_row hν hfin a j (K * (4 / ν ^ 2)) _ (fun z => by positivity) fun z => ?_⟩
  · calc _ ≤ ‖F ![((0 : Pt ℤ), a), (z, j)]‖ * K := hg z
      _ ≤ (Real.exp (ν * pdist (0 : Pt ℤ) z) * ‖F ![((0 : Pt ℤ), a), (z, j)]‖) * K := by
          gcongr; nlinarith [hE z, hn z]
      _ = _ := by ring
  · have h1 : |((z b : ℤ) : ℝ)| ≤ Real.exp (ν * pdist (0 : Pt ℤ) z) / ν := by
      have := Lib.Taylor.abs_coord_le_QuadEven z b
      have h2 : (pdist (0 : Pt ℤ) z : ℝ) ≤ Real.exp (ν * pdist (0 : Pt ℤ) z) / ν := by
        rw [le_div_iff₀ hν]
        nlinarith [Real.add_one_le_exp (ν * pdist (0 : Pt ℤ) z)]
      linarith
    calc _ ≤ (Real.exp (ν * pdist (0 : Pt ℤ) z) / ν) * (‖F ![((0 : Pt ℤ), a), (z, j)]‖ * K) :=
          mul_le_mul h1 (hg z) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · have h1 : ((z b : ℤ) : ℝ) ^ 2 ≤ 4 / ν ^ 2 * Real.exp (ν * pdist (0 : Pt ℤ) z) := by
      have h0 := Lib.Taylor.abs_coord_le_QuadEven z b
      have h3 : ((z b : ℤ) : ℝ) ^ 2 ≤ (pdist (0 : Pt ℤ) z : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      exact h3.trans (sq_le_exp hν (hd z))
    calc _ ≤ (4 / ν ^ 2 * Real.exp (ν * pdist (0 : Pt ℤ) z)) * (‖F ![((0 : Pt ℤ), a), (z, j)]‖ * K) :=
          mul_le_mul h1 (hg z) (abs_nonneg _) (by positivity)
      _ = _ := by ring

/-- The symbol on the basis vectors `e_a, e_j` is the transform of the row. -/
theorem symbol_row (F : Form N 2) (a j : Dir) (k : Dir → ℝ) (Xs : Fin 2 → Lie N) :
    Form.symbol (l := 1) F (fun _ => -k) ![Pi.single a 1, Pi.single j 1] Xs =
      ∑' z : Pt ℤ, (F ![((0 : Pt ℤ), a), (z, j)] Xs : ℂ) * ewave (-k) z := by
  unfold Form.symbol
  rw [← Function.Injective.tsum_eq (g := fun z : Pt ℤ => ((![a, j] : Fin 2 → Dir), fun _ : Fin 1 => z))]
  · refine tsum_congr fun z => ?_
    have hc : (Fin.cons ((0 : Pt ℤ), (![a, j] : Fin 2 → Dir) 0)
        (fun s : Fin 1 => (z, (![a, j] : Fin 2 → Dir) s.succ)) : Fin 2 → Link ℤ) =
        ![((0 : Pt ℤ), a), (z, j)] := by
      funext i; fin_cases i <;> rfl
    simp only [hc, Fin.prod_univ_one]
    simp
  · intro z z' h
    have := congrArg (fun t : (Fin 2 → Dir) × (Fin 1 → Pt ℤ) => t.2 0) h
    simpa using this
  · intro t ht
    rw [Function.mem_support] at ht
    have h0 : t.1 0 = a := by
      by_contra h; apply ht; rw [Fin.prod_univ_two]; simp [Pi.single_apply, h]
    have h1 : t.1 1 = j := by
      by_contra h; apply ht; rw [Fin.prod_univ_two]; simp [Pi.single_apply, h]
    refine ⟨t.2 0, Prod.ext ?_ ?_⟩
    · funext i; fin_cases i
      · exact h0.symm
      · exact h1.symm
    · funext i
      rw [Subsingleton.elim i 0]

theorem eq_zero_of_le_mul {M D ρ : ℝ} (hρ : 0 < ρ) (h : ∀ t, 0 < t → t < ρ → |M| ≤ D * t) : M = 0 := by
  by_contra hM
  have hM' : 0 < |M| := abs_pos.2 hM
  set t := min (ρ / 2) (|M| / (2 * (|D| + 1)))
  have ht : 0 < t := lt_min (by linarith) (by positivity)
  have ht2 : t < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h1 := h t ht ht2
  have h2 : t ≤ |M| / (2 * (|D| + 1)) := min_le_right _ _
  have h3 : D * t ≤ |D| * t := mul_le_mul_of_nonneg_right (le_abs_self D) ht.le
  have h4 : |D| * t ≤ |D| * (|M| / (2 * (|D| + 1))) := mul_le_mul_of_nonneg_left h2 (abs_nonneg D)
  have h5 : |D| * (|M| / (2 * (|D| + 1))) < |M| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg D]
  linarith

theorem kEuc_line (b : Dir) {t : ℝ} (ht : 0 ≤ t) : kEuc (fun i => if i = b then t else 0) = t := by
  unfold kEuc
  have : ∑ i : Dir, (if i = b then t else 0) ^ 2 = t ^ 2 := by
    simp [ite_pow, Finset.sum_ite_eq']
  rw [this, Real.sqrt_sq ht]

theorem ewave_line (b : Dir) (t : ℝ) (z : Pt ℤ) :
    ewave (-fun i => if i = b then t else 0) z = Complex.exp (((-(t * ((z b : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  unfold ewave kdot
  congr 3
  simp [ite_mul, Finset.sum_ite_eq']

theorem prod_norm_basis (a j : Dir) :
    ∏ s : Fin 2, ‖(![Pi.single a 1, Pi.single j 1] : Fin 2 → Dir → ℂ) s‖ = 1 := by
  rw [Fin.prod_univ_two]
  simp [Pi.norm_single]

/-- **The first moments of a row vanish** under the bound `|F̂(k,-k)| ≤ C'|k|²` near zero. -/
theorem moment_row_zero {F : Form N 2} {ν : ℝ} (hν : 0 < ν) (hfin : F.wnorm ν ≠ ⊤) {C' ρ : ℝ}
    (hρ : 0 < ρ) (hb : ∀ k : Dir → ℝ, kEuc k < ρ → ∀ (v : Fin 2 → Dir → ℂ) (Xs : Fin 2 → Lie N),
      ‖Form.symbol (l := 1) F (fun _ => -k) v Xs‖ ≤ C' * kEuc k ^ 2 * (∏ s, ‖v s‖) * ∏ s, ‖Xs s‖)
    (a j b : Dir) (Xs : Fin 2 → Lie N) :
    ∑' z : Pt ℤ, ((z b : ℤ) : ℝ) * F ![((0 : Pt ℤ), a), (z, j)] Xs = 0 := by
  set g : Pt ℤ → ℝ := fun z => F ![((0 : Pt ℤ), a), (z, j)] Xs with hgdef
  obtain ⟨s0, s1, s2⟩ := summable_moments hν hfin a j b Xs
  set K := ∏ s, ‖Xs s‖
  set S2 := ∑' z : Pt ℤ, ((z b : ℤ) : ℝ) ^ 2 * |g z|
  refine eq_zero_of_le_mul (D := C' * K + 2 * S2) hρ fun t ht htρ => ?_
  set k : Dir → ℝ := fun i => if i = b then t else 0
  have hk := kEuc_line b ht.le
  have hsym := hb k (by rw [hk]; exact htρ) ![Pi.single a 1, Pi.single j 1] Xs
  rw [symbol_row, hk, prod_norm_basis, mul_one] at hsym
  have hsc : Summable fun z : Pt ℤ => (g z : ℂ) * ewave (-k) z := by
    refine Summable.of_norm_bounded s0 fun z => ?_
    rw [ewave_line, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hsin : Summable fun z : Pt ℤ => g z * Real.sin (t * ((z b : ℤ) : ℝ)) :=
    Summable.of_norm_bounded s0 fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hm : Summable fun z : Pt ℤ => ((z b : ℤ) : ℝ) * g z :=
    Summable.of_norm_bounded s1 fun z => by rw [Real.norm_eq_abs, abs_mul]
  have him : (∑' z : Pt ℤ, (g z : ℂ) * ewave (-k) z).im =
      -∑' z : Pt ℤ, g z * Real.sin (t * ((z b : ℤ) : ℝ)) := by
    rw [Complex.im_tsum hsc, ← tsum_neg]
    refine tsum_congr fun z => ?_
    rw [ewave_line, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg, mul_neg]
  have hS : |∑' z : Pt ℤ, g z * Real.sin (t * ((z b : ℤ) : ℝ))| ≤ C' * t ^ 2 * K := by
    rw [← abs_neg, ← him]
    exact (Complex.abs_im_le_norm _).trans hsym
  have hdiff : |∑' z : Pt ℤ, g z * Real.sin (t * ((z b : ℤ) : ℝ)) -
      t * ∑' z : Pt ℤ, ((z b : ℤ) : ℝ) * g z| ≤ 2 * t ^ 2 * S2 := by
    rw [← tsum_mul_left, ← Summable.tsum_sub hsin (hm.mul_left t)]
    have hpt : ∀ z : Pt ℤ, ‖g z * Real.sin (t * ((z b : ℤ) : ℝ)) - t * (((z b : ℤ) : ℝ) * g z)‖ ≤
        2 * t ^ 2 * (((z b : ℤ) : ℝ) ^ 2 * |g z|) := by
      intro z
      have h1 := sin_sub_le (t * ((z b : ℤ) : ℝ))
      rw [Real.norm_eq_abs, show g z * Real.sin (t * ((z b : ℤ) : ℝ)) - t * (((z b : ℤ) : ℝ) * g z) =
        g z * (Real.sin (t * ((z b : ℤ) : ℝ)) - t * ((z b : ℤ) : ℝ)) by ring, abs_mul]
      calc |g z| * |Real.sin (t * ((z b : ℤ) : ℝ)) - t * ((z b : ℤ) : ℝ)|
          ≤ |g z| * (2 * (t * ((z b : ℤ) : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = _ := by ring
    have hs2 : Summable fun z : Pt ℤ => 2 * t ^ 2 * (((z b : ℤ) : ℝ) ^ 2 * |g z|) := s2.mul_left _
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hs2)).trans ?_
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hpt (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hs2) hs2
  set M := ∑' z : Pt ℤ, ((z b : ℤ) : ℝ) * g z
  have htM : t * |M| ≤ t * ((C' * K + 2 * S2) * t) := by
    have h1 : |t * M| ≤ C' * t ^ 2 * K + 2 * t ^ 2 * S2 := by
      have := abs_sub_abs_le_abs_sub (t * M) (∑' z : Pt ℤ, g z * Real.sin (t * ((z b : ℤ) : ℝ)))
      rw [abs_sub_comm] at hdiff
      linarith
    rw [abs_mul, abs_of_pos ht] at h1
    nlinarith
  exact le_of_mul_le_mul_left htM ht

end YMFlow.M2.Proofs.Curls
