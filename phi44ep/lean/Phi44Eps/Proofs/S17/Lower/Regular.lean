module

public import Phi44Eps.Proofs.S17.Lower.Pairs
import Phi44Eps.Proofs.S16.Windows.Size
import Phi44Eps.Proofs.S17.Lower.Envelope
import Phi44Eps.Proofs.S17.Sites.Near

/-!
# The gradient on a regular pair

Paper `paper/phi44eps.tex`, Steps 2–4. For the pair `(m,j)` let `𝒢_{m,j}` be the restriction of `𝒢_s` to the sites in `S_m` and to the event `2^j ≤ ς_{s,x₀}(h_s) < 2^{j+1}`. The function `u = w_s⁻¹ 𝒢_{m,j}` (`pairFun`) is used
as the test function, and its pairing with `𝒢_s` is `N² = E[w_s⁻¹|𝒢_{m,j}|²]`. As `E[|u|²] ≤ 2^{-j/2} N²`, the bound of the pairing gives `N² ≤ C Λ_s 2^{-(m+j)/10} ℬ²` for a regular pair (`regular_le`). The paper argues by duality with a
supremum over all `u`; the orthogonal pieces of `𝒢_s` itself make the sum over the pairs a sum of squares.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Lower

variable {c₁ C₀ A Rmax T R κ s : ℝ} {C : Consts} {J : JunctionConstants} {M : ObsModel} {h b : M.Fld} {x₀ : TorusSite M.N} {N₁ N₂ N₃ m j : ℕ}

open Classical in
/-- `u = w_s⁻¹ 𝒢_{m,j}`. -/
@[expose] noncomputable def pairFun (M : ObsModel) (s R : ℝ) (h : M.Fld) (κ : ℝ) (b : M.Fld) (x₀ : TorusSite M.N) (m j : ℕ) (k : M.Fld) : M.Fld := fun x =>
  if (2 ^ j ≤ M.size s x₀ k ∧ M.size s x₀ k ≤ 2 * 2 ^ j) ∧ x ∈ shell R x₀ m then (M.size s x₀ k ^ (1 / 2 : ℝ))⁻¹ * max (visGrad M s R h κ b k x) 0 else 0

theorem pairFun_nonneg (hs : 0 ≤ s) (k : M.Fld) : 0 ≤ pairFun M s R h κ b x₀ m j k := fun x => by
  have h1 : 0 ≤ M.size s x₀ k := zero_le_one.trans (one_le_obsSize hs _ _)
  rw [pairFun]
  split_ifs
  · exact mul_nonneg (inv_nonneg.2 (Real.rpow_nonneg h1 _)) (le_max_right _ _)
  · exact le_rfl

theorem measurable_pairFun (hM : M.IsAdmissible) (hs : 0 < s) : Measurable (pairFun M s R h κ b x₀ m j) := by
  classical
  refine Measurable.of_eval fun x => ?_
  have hς := sizeMeasurableSites M s x₀
  have hG := (measurable_pi_apply x).comp (measurable_visGrad (R := R) (h := h) (κ := κ) (b := b) hM hs)
  refine Measurable.ite ?_ ((hς.pow_const _).inv.mul (hG.max measurable_const)) measurable_const
  by_cases hx : x ∈ shell R x₀ m
  · simp only [hx, and_true]
    exact (measurableSet_le measurable_const hς).inter (measurableSet_le hς measurable_const)
  · simp only [hx, and_false]
    exact MeasurableSet.empty

/-- `|u|² ≤ 2^{-j/2} ⟨u, 𝒢_s⟩` and `|u|² ≤ |𝒢_s|²` where `𝒢_s ≥ 0`. -/
theorem sqNorm_pairFun_le (hs : 0 ≤ s) {k : M.Fld} (hk : 0 ≤ visGrad M s R h κ b k) :
    sqNorm (pairFun M s R h κ b x₀ m j k) ≤ ((2 : ℝ) ^ j) ^ (-(1 / 2) : ℝ) * (pairFun M s R h κ b x₀ m j k ⬝ᵥ visGrad M s R h κ b k) ∧ sqNorm (pairFun M s R h κ b x₀ m j k) ≤ sqNorm (visGrad M s R h κ b k) := by
  have hς : 1 ≤ M.size s x₀ k := one_le_obsSize hs _ _
  have hm (x : TorusSite M.N) : max (visGrad M s R h κ b k x) 0 = visGrad M s R h κ b k x := max_eq_left (hk x)
  have hw : 1 ≤ M.size s x₀ k ^ (1 / 2 : ℝ) := Real.one_le_rpow hς (by norm_num)
  have hw1 : (M.size s x₀ k ^ (1 / 2 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw
  have hw0 : 0 < (M.size s x₀ k ^ (1 / 2 : ℝ))⁻¹ := by positivity
  rw [dotProduct, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun x _ => ?_, Finset.sum_le_sum fun x _ => ?_⟩
  · rw [pairFun]
    split_ifs with hx
    · rw [hm]
      have h1 : (M.size s x₀ k ^ (1 / 2 : ℝ))⁻¹ ≤ ((2 : ℝ) ^ j) ^ (-(1 / 2) : ℝ) := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hx.1.1 (by norm_num))
      calc _ = (M.size s x₀ k ^ (1 / 2 : ℝ))⁻¹ * ((M.size s x₀ k ^ (1 / 2 : ℝ))⁻¹ * visGrad M s R h κ b k x * visGrad M s R h κ b k x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg hw0.le (hk x)) (hk x))
    · simp
  · rw [pairFun]
    split_ifs with hx
    · rw [hm, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hw0.le hw1)
    · simpa using sq_nonneg _

/-- **The bound for a regular pair.** -/
theorem regular_le (C : Consts) (hC : C.Pos) (c₁ : ℝ) (hc : 0 < c₁) (hc1 : c₁ ≤ 1 / 8) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (N₁ N₂ N₃ : ℕ) (hN : 21 * N₁ + 8 ≤ N₂) (hN' : 2 * N₂ ≤ N₃) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A Rmax T R κ s : ℝ) (J : JunctionConstants) (M : ObsModel) (h b : M.Fld) (x₀ : TorusSite M.N) (m j : ℕ),
      Big C A N₁ N₂ N₃ → 50 * N₂ ≤ A → Ctx c₁ C₀ A C J M Rmax T R κ b → 4 * M.s₀ ≤ s → s ≤ R → (2 ^ j * 2 ^ m * logScale J M T R κ s) ^ N₃ ≤ sbar M T κ s / (4 * M.s₀) →
      4 * J.Λ ^ 2 ≤ Real.log (sbar M T κ s / (4 * M.s₀)) → (∀ s', 4 * M.s₀ ≤ s' → s' ≤ s / Real.exp 1 → Claim c₁ J M T R h κ x₀ b s') →
      ∫⁻ k, .ofReal (pairFun M s R h κ b x₀ m j k ⬝ᵥ visGrad M s R h κ b k) ∂M.obsLaw s (.ofReal R) h ≤
        ENNReal.ofReal (K * logScale J M T R κ s * ((2 : ℝ) ^ j * 2 ^ m) ^ (-(1 / 10) : ℝ) * bSq c₁ J M T R h κ x₀ b s) := by
  obtain ⟨K, hK, H⟩ := pair_le C hC c₁ hc hc1 C₀ hC₀ N₁ N₂ N₃
  refine ⟨K ^ 2, by positivity, fun A Rmax T R κ s J M h b x₀ m j hB hA cx hs hsR hreg hPΛ hcl => ?_⟩
  have hM := cx.adm
  have h0 := cx.s₀_pos
  have hs0 : 0 < s := by linarith
  have hs1 : M.s₀ < s := by linarith
  set L := logScale J M T R κ s with hLd
  set G := visGrad M s R h κ b with hG
  set u := pairFun M s R h κ b x₀ m j with hu
  set B := bSq c₁ J M T R h κ x₀ b s with hBd
  have hBn : 0 ≤ B := cx.bSq_nonneg hs
  have hΛ : 32 ≤ J.Λ := hB.A_ge.trans cx.Λ_ge
  have hL2 : 2 ≤ L := by nlinarith [cx.Λ_sq_le hs hsR]
  have hx : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  have hy : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have hxy : (1 : ℝ) ≤ 2 ^ j * 2 ^ m := one_le_mul_of_one_le_of_one_le hx hy
  set D := 2 ^ j * 2 ^ m * L with hD
  have hLD : L ≤ D := le_mul_of_one_le_left (by linarith) hxy
  have hD2 : 2 ≤ D := hL2.trans hLD
  have hsign : ∀ᵐ k ∂M.obsLaw s (.ofReal R) h, 0 ≤ G k := (grad_mem hM hs1 hsR cx.le_R cx.κ_pos cx.b_nonneg cx.inputs).mono fun k hk => hk.1
  -- the numbers `U` and `N²` are finite
  have hGfin : ∫⁻ k, .ofReal (sqNorm (G k)) ∂M.obsLaw s (.ofReal R) h ≠ ⊤ := ((lintegral_sqNorm_grad_le cx.inputs hs1 hsR cx.le_R cx.κ_pos cx.b_nonneg).trans_lt ENNReal.ofReal_lt_top).ne
  have hUfin : ∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h ≠ ⊤ :=
    ((lintegral_mono_ae (hsign.mono fun k hk => ENNReal.ofReal_le_ofReal (sqNorm_pairFun_le hs0.le hk).2)).trans_lt (lt_top_iff_ne_top.2 hGfin)).ne
  set U := (∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h).toReal with hU
  have hUe : ∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h = .ofReal U := (ENNReal.ofReal_toReal hUfin).symm
  have hpf : PairFn M R h x₀ s m j U u := by
    refine ⟨measurable_pairFun hM hs0, pairFun_nonneg hs0.le, fun k x hx => ?_, fun k hk => ?_, ENNReal.toReal_nonneg, hUe⟩
    · rw [hu, pairFun, ite_eq_right fun h1 => hx h1.2]
    · by_contra hlt
      refine hk (funext fun x => ?_)
      rw [hu, pairFun, ite_eq_right fun h1 => hlt h1.1.2]
      rfl
  -- the lengths
  obtain ⟨ℓ', ρ, sc⟩ := exists_scale hM hs cx.hyp.le_length hN hD2 ((pow_le_pow_right₀ (by linarith) hN').trans hreg)
  have hℓ0 : 0 < ℓ' := by linarith [sc.le_len]
  obtain ⟨κ', hκκ, hlen, hinv⟩ := exists_rate hM cx.le_T cx.κ_pos hℓ0 sc.len_le
  have hρ0 : 0 < ρ := by
    rw [sc.ρ_eq]
    positivity
  have hRs : R / s ≤ Real.exp L := (div_le_div_of_nonneg_left cx.R_pos.le (cx.sbar_pos hs) (min_le_left _ _)).trans (cx.ratio_le_exp hs)
  have hT := testSq_le hpf sc hs0 hℓ0 hρ0 (by linarith) hRs hD
  obtain ⟨hv, -⟩ := near_le cx hs hsR (by linarith) hpf sc hκκ hlen hinv hT
  have pc : PairCtx c₁ C₀ A C J M Rmax T R κ h b x₀ N₁ N₂ N₃ κ' s D ℓ' ρ U m j u := ⟨cx, hs, hsR, hD2, hLD, hreg, hPΛ, hpf, sc, hκκ, hlen, hinv, hT, hv⟩
  have h1 := H A Rmax T R κ κ' s D ℓ' ρ U J M h b x₀ u m j hB hA pc (by linarith) hD hcl
  -- the inequality for `N²`
  have hNfin := (h1.trans_lt ENNReal.ofReal_lt_top).ne
  set N := (∫⁻ k, .ofReal (u k ⬝ᵥ G k) ∂M.obsLaw s (.ofReal R) h).toReal with hN2
  have hNe : ∫⁻ k, .ofReal (u k ⬝ᵥ G k) ∂M.obsLaw s (.ofReal R) h = .ofReal N := (ENNReal.ofReal_toReal hNfin).symm
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hUN : U ≤ ((2 : ℝ) ^ j) ^ (-(1 / 2) : ℝ) * N := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity), ← hUe, ← hNe, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hsign.mono fun k hk => ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (sqNorm_pairFun_le hs0.le hk).1
  rw [hNe] at h1 ⊢
  refine ENNReal.ofReal_le_ofReal ?_
  have hx0 : (0 : ℝ) < 2 ^ j := by positivity
  have hxy0 : (0 : ℝ) < 2 ^ j * 2 ^ m := by positivity
  set q := ((2 : ℝ) ^ j * 2 ^ m) ^ (-(1 / 20) : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have h2 : N ≤ K * (√L * ((2 ^ j) ^ (1 / 4 : ℝ) * q)) * (√U * √B) := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have h3 : √U ≤ ((2 : ℝ) ^ j) ^ (-(1 / 4) : ℝ) * √N := by
    refine (Real.sqrt_le_sqrt hUN).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    norm_num
  have h4 : N ≤ K * √L * q * √B * √N := by
    calc N ≤ K * (√L * ((2 ^ j) ^ (1 / 4 : ℝ) * q)) * (((2 : ℝ) ^ j) ^ (-(1 / 4) : ℝ) * √N * √B) := h2.trans (by gcongr)
      _ = K * √L * q * √B * √N * (((2 : ℝ) ^ j) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ j) ^ (-(1 / 4) : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  have h5 : √N ≤ K * √L * q * √B := by
    rcases (Real.sqrt_nonneg N).eq_or_lt with h6 | h6
    · rw [← h6]
      positivity
    · refine le_of_mul_le_mul_right ?_ h6
      rwa [Real.mul_self_sqrt hN0]
  calc N = √N ^ 2 := (Real.sq_sqrt hN0).symm
    _ ≤ (K * √L * q * √B) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
    _ = K ^ 2 * √L ^ 2 * q ^ 2 * √B ^ 2 := by ring
    _ = _ := by
      have e1 : q ^ 2 = ((2 : ℝ) ^ j * 2 ^ m) ^ (-(1 / 10) : ℝ) := by
        rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hxy0.le]
        norm_num
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hBn, e1]

end Phi44Eps.Proofs.Lower
