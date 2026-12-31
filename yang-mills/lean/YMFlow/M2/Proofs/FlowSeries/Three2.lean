module

public import YMFlow.M2.Proofs.FlowSeries.Three
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Misc.Misc14

/-!
# Part (iii) of l.flowseries at `m = ∞` (helper)

Both sides of (e.change) at level `m`, evaluated at `(es, Xs)`, converge: the left side to `G'_{∞,h,l}` (l.graphs (ii)
for the weights `≥ 1`, `K_m' = K_{m+1} → K_∞ = K_∞'` for the weight `0`), the right side to the combination with
`a_∞` and `W_∞` (the `a^{(h)}_i` are polynomials in `a_1, …, a_i`, x.jetform `PartCoup`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FlowSeries

open YMFlow Filter Topology
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : PertFlow K q}
  {Winf : Fin (q + 1) → LocalAction N Fd.c Fd.Cj} {ainf : ℕ → ℝ}

theorem tendsto_bpow (K : Construction N ε) (C : ℝ) :
    Tendsto (fun m : ℕ => C * ((K.b : ℝ)⁻¹) ^ m) atTop (𝓝 0) := by
  have hb : (3 : ℝ) ≤ K.b := by exact_mod_cast K.three_le_b
  have h1 : (K.b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h0 : 0 ≤ (K.b : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul C

/-- The left side of (e.change) converges. -/
theorem lhs_tendsto (hKm : KmAll.Stmt N ε K) (hG : GraphsBound.Stmt N ε K) (hD : DerivNorm.Stmt N)
    (hlim : IsLimitActions Fd.a Fd.W Winf ainf) {Kinf : Kern} (hK : IsKinf K.params Kinf) (H : HaarChart N)
    {h l : ℕ} (hl : 2 ≤ l) (hlj : l + 2 * h ≤ 2 * q + 3) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    Tendsto (fun m => GprimeZ K H q (Kseq K.params m) (actionForms (Fd.W m)) h l es Xs) atTop
      (𝓝 (GprimeZ K H q Kinf (actionForms Winf) h l es Xs)) := by
  by_cases h0 : h = 0 ∧ l = 2
  · obtain ⟨rfl, rfl⟩ := h0
    obtain ⟨_c₀, _ν₀, _Ckm, -, -, -, -, hinf⟩ := km_facts hKm
    simp only [gprimeZ_zero_two]
    rw [(hinf Kinf hK).2.1]
    exact toForm_prime_tendsto (fun m => Kseq K.params (m + 1)) Kinf
      (fun e e' => (hK e e').comp (tendsto_add_atTop_nat 1)) es Xs
  have hw1 : 1 ≤ l + 2 * h - 2 := by omega
  obtain ⟨c', νl, Cr, hc', hνl, -, hrates⟩ := limit_rates hlim (2 * q + 3)
  obtain ⟨η, ν, Ckm, hη, hη1, hν, hνl', -, hm, hinf, hGI⟩ := setup hKm hD Fd (2 * q + 1) hνl
  obtain ⟨ν', Cg, hν', -, hlip⟩ := hG.2 (2 * q + 1) η ν hη hη1 hν
  set δ : ℕ → ℝ := fun m => |Ckm| * ((K.b : ℝ)⁻¹) ^ m + |Cr| * Real.exp (-(c' * m))
  have hb0 : ∀ m : ℕ, 0 ≤ ((K.b : ℝ)⁻¹) ^ m := fun m => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) m
  have hδK : ∀ m, (Kseq K.params m - Kinf).wnorm ν ≤ ENNReal.ofReal (δ m) := fun m =>
    ((hinf Kinf hK).2 m).trans (ENNReal.ofReal_le_ofReal (by
      have := mul_le_mul_of_nonneg_right (le_abs_self Ckm) (hb0 m)
      have := mul_nonneg (abs_nonneg Cr) (Real.exp_pos (-(c' * m))).le
      simp only [δ]; linarith))
  have hδG : ∀ m, ∀ h' ≤ q, ∀ l', 2 ≤ l' → 1 ≤ l' + 2 * h' - 2 → l' + 2 * h' - 2 ≤ l + 2 * h - 2 →
      (actionForms (Fd.W m) h' l' - actionForms Winf h' l').wnorm ν ≤ ENNReal.ofReal (δ m) := by
    intro m h' hh' l' hl' _ hll
    rw [Lib.Misc.actionForms_eq _ (Nat.lt_succ_of_le hh') (by omega), Lib.Misc.actionForms_eq _ (Nat.lt_succ_of_le hh') (by omega)]
    refine (Lib.OneStep.wnorm_mono_Actions _ hνl').trans ((hrates l' (by omega) (by omega) m _).trans
      (ENNReal.ofReal_le_ofReal ?_))
    have := mul_le_mul_of_nonneg_right (le_abs_self Cr) (Real.exp_pos (-(c' * m))).le
    have := mul_nonneg (abs_nonneg Ckm) (hb0 m)
    simp only [δ]; linarith
  have hbound : ∀ m, (GprimeZ K H q (Kseq K.params m) (actionForms (Fd.W m)) h l -
      GprimeZ K H q Kinf (actionForms Winf) h l).wnorm ν' ≤ ENNReal.ofReal (|Cg| * δ m) := by
    intro m
    have hδ0 : 0 ≤ δ m := by
      have := mul_nonneg (abs_nonneg Ckm) (hb0 m)
      have := mul_nonneg (abs_nonneg Cr) (Real.exp_pos (-(c' * m))).le
      simp only [δ]; linarith
    refine (hlip H q _ _ _ _ (hm m) (hinf Kinf hK).1 (hGI _) (hGI _) h l (by omega) hw1 (by omega)
      (ENNReal.ofReal (δ m)) (hδK m) (hδG m)).trans ?_
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
    gcongr
    exact le_abs_self _
  have hδt : Tendsto (fun m => |Cg| * δ m) atTop (𝓝 0) := by
    have := ((tendsto_bpow K |Ckm|).add (Lib.Misc.tendsto_rate |Cr| c' hc')).const_mul |Cg|
    simp only [add_zero, mul_zero] at this
    exact this
  exact tendsto_of_wnorm (by omega) hν'.le _ _ _ hδt hbound es Xs

/-- The numbers `a^{(h')}_i` converge. -/
theorem coup_tendsto (hJ : JetForm.Stmt N) (hlim : IsLimitActions Fd.a Fd.W Winf ainf) (h' : ℕ) {i : ℕ}
    (hi : i ≤ q) : Tendsto (fun m => M2.coupCoeff q (Fd.a m) h' i) atTop (𝓝 (M2.coupCoeff q ainf h' i)) := by
  obtain ⟨c', -, Cr, hc', -, ha, -⟩ := limit_rates hlim 0
  obtain ⟨p, hp⟩ := hJ.2.2.2.2 q h' i hi
  simp only [hp]
  refine ((MvPolynomial.continuous_eval p).tendsto _).comp (tendsto_pi_nhds.2 fun k => ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) (Lib.Misc.tendsto_rate Cr c' hc')
  rw [Real.norm_eq_abs]
  exact ha m _ (by omega) (by omega)

theorem af_tendsto (hlim : IsLimitActions Fd.a Fd.W Winf ainf) (h' : ℕ) {l : ℕ} (hl : 1 ≤ l)
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    Tendsto (fun m => actionForms (Fd.W (m + 1)) h' l es Xs) atTop (𝓝 (actionForms Winf h' l es Xs)) := by
  by_cases hh : h' < q + 1
  · simp only [Lib.Misc.actionForms_eq _ hh hl]
    exact (coverForm_tendsto hlim ⟨h', hh⟩ l hl es Xs).comp (tendsto_add_atTop_nat 1)
  · unfold actionForms
    simp only [dif_pos hl, dif_neg hh]
    exact tendsto_const_nhds

/-- (e.change) at `m = ∞`. -/
theorem jetChange_inf (hKm : KmAll.Stmt N ε K) (hG : GraphsBound.Stmt N ε K) (hO : Output.Stmt N ε K)
    (hJ : JetForm.Stmt N) (hD : DerivNorm.Stmt N) (hlim : IsLimitActions Fd.a Fd.W Winf ainf) {Kinf : Kern}
    (hK : IsKinf K.params Kinf) (H : HaarChart N) :
    M2.IsJetChange K H q Kinf (actionForms Winf) ainf (actionForms Winf) := by
  intro h l hl hlj
  funext es
  ext Xs
  rw [form_sum_apply]
  have hL := lhs_tendsto hKm hG hD hlim hK H hl hlj es Xs
  have heq : ∀ m, GprimeZ K H q (Kseq K.params m) (actionForms (Fd.W m)) h l es Xs =
      ∑ i ∈ Finset.range (h + 1), M2.coupCoeff q (Fd.a m) (h - i) i *
        actionForms (Fd.W (m + 1)) (h - i) l es Xs := fun m => by
    rw [jetChange_m hO hJ Fd H m h l hl hlj, form_sum_apply]
  simp only [heq] at hL
  refine tendsto_nhds_unique hL ?_
  refine tendsto_finsetSum _ fun i hi => ?_
  have hi' : i ≤ q := by have := Finset.mem_range.1 hi; omega
  exact (coup_tendsto hJ hlim _ hi').mul (af_tendsto hlim _ (by omega) es Xs)

theorem gprime_one_inf (hO : Output.Stmt N ε K) (hD : DerivNorm.Stmt N)
    (hlim : IsLimitActions Fd.a Fd.W Winf ainf) {Kinf : Kern} (hK : IsKinf K.params Kinf) (H : HaarChart N)
    (h : ℕ) : GprimeZ K H q Kinf (actionForms Winf) h 1 = 0 := by
  have := (hO.2.1 q Fd.c Fd.Cj Winf (sdb_Winf0 hD hlim) H).2 h
  rwa [kernel_eq_Kinf hD hlim hK] at this

/-- **Part (iii).** -/
theorem partIII (hKm : KmAll.Stmt N ε K) (hG : GraphsBound.Stmt N ε K) (hO : Output.Stmt N ε K)
    (hJ : JetForm.Stmt N) (hD : DerivNorm.Stmt N) (Fd : PertFlow K q) : M2.FlowSeries.PartIII K Fd :=
  fun H => ⟨fun m => ⟨jetChange_m hO hJ Fd H m, fun h _ _ => gprime_one_m hO Fd H m h⟩,
    fun _ _ hlim _ hK => ⟨jetChange_inf hKm hG hO hJ hD hlim hK H,
      fun h _ _ => gprime_one_inf hO hD hlim hK H h⟩⟩

end YMFlow.M2.Proofs.FlowSeries
