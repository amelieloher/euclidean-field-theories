module

public import YMFlow.M2.Proofs.Polynomials.S2Pt
public import YMFlow.M2.Proofs.Polynomials.RGlob
public import YMFlow.M2.Proofs.Polynomials.S2Decay
public import YMFlow.M2.Proofs.Polynomials.HalfMG
public import YMFlow.Lib.Graphs.Graphs06

/-!
# Polynomials, helper (Step 2): `𝓜_𝓡 f` satisfies the hypothesis of the interpolation

The functions with two continuous derivatives which, with them, grow at most polynomially (`PG`) are closed under
sums, products and the composition with a linear map of norm at most one; the polynomials `p_k` (temperate) and the
derivatives `r_k` of `𝓡` (bounded with their first derivatives on the torus) are in the class, so is
`𝓜_𝓡 f = Σ_k Γ(e₁,e₂) p_k r_k`, and with `zeroTree` this is M1 `InterpHyp`.
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow MvPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two continuous derivatives which, with the function, grow at most polynomially. -/
def PG (g : E → ℝ) : Prop :=
  ContDiff ℝ 2 g ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ q : ℕ, ∀ x, ∀ i ≤ 2, ‖iteratedFDeriv ℝ i g x‖ ≤ C * (1 + ‖x‖) ^ q

omit [NormedSpace ℝ E] in
theorem pow_mono_one_add (x : E) {q q' : ℕ} (h : q ≤ q') : (1 + ‖x‖) ^ q ≤ (1 + ‖x‖) ^ q' :=
  pow_le_pow_right₀ (by linarith [norm_nonneg x]) h

theorem PG_of_temperate {g : E → ℝ} (hg : Function.HasTemperateGrowth g) : PG g := by
  refine ⟨hg.1.of_le (WithTop.coe_le_coe.mpr le_top), ?_⟩
  obtain ⟨k0, C0, h0⟩ := hg.2 0
  obtain ⟨k1, C1, h1⟩ := hg.2 1
  obtain ⟨k2, C2, h2⟩ := hg.2 2
  refine ⟨max (max C0 C1) (max C2 0), le_max_of_le_right (le_max_right _ _), k0 + k1 + k2, fun x i hi => ?_⟩
  have key : ∀ (C : ℝ) (k : ℕ), ‖iteratedFDeriv ℝ i g x‖ ≤ C * (1 + ‖x‖) ^ k →
      C ≤ max (max C0 C1) (max C2 0) → k ≤ k0 + k1 + k2 →
      ‖iteratedFDeriv ℝ i g x‖ ≤ max (max C0 C1) (max C2 0) * (1 + ‖x‖) ^ (k0 + k1 + k2) := by
    intro C k h hC hk
    refine h.trans ?_
    have hp0 : 0 ≤ (1 + ‖x‖) ^ k := by positivity
    rcases le_total C 0 with hC0 | hC0
    · exact (mul_nonpos_of_nonpos_of_nonneg hC0 hp0).trans (by positivity)
    · exact mul_le_mul hC (pow_mono_one_add x hk) hp0 (hC0.trans hC)
  interval_cases i
  · exact key C0 k0 (h0 x) (le_max_of_le_left (le_max_left _ _)) (by omega)
  · exact key C1 k1 (h1 x) (le_max_of_le_left (le_max_right _ _)) (by omega)
  · exact key C2 k2 (h2 x) (le_max_of_le_right (le_max_left _ _)) (by omega)

theorem PG_of_bounded {g : E → ℝ} (hg : ContDiff ℝ 2 g) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x, ∀ i ≤ 2, ‖iteratedFDeriv ℝ i g x‖ ≤ M) : PG g :=
  ⟨hg, M, hM, 0, fun x i hi => by rw [pow_zero, mul_one]; exact h x i hi⟩

theorem PG_mul {f g : E → ℝ} (hf : PG f) (hg : PG g) : PG fun x => f x * g x := by
  obtain ⟨hf2, Cf, hCf, qf, hbf⟩ := hf
  obtain ⟨hg2, Cg, hCg, qg, hbg⟩ := hg
  refine ⟨hf2.mul hg2, 4 * (Cf * Cg), by positivity, qf + qg, fun x i hi => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hf2 hg2 x (by exact_mod_cast hi)).trans ?_
  have hterm : ∀ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j f x‖ *
      ‖iteratedFDeriv ℝ (i - j) g x‖ ≤ (i.choose j : ℝ) * (Cf * Cg * (1 + ‖x‖) ^ (qf + qg)) := by
    intro j hj
    have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc ‖iteratedFDeriv ℝ j f x‖ * ‖iteratedFDeriv ℝ (i - j) g x‖
        ≤ (Cf * (1 + ‖x‖) ^ qf) * (Cg * (1 + ‖x‖) ^ qg) :=
          mul_le_mul (hbf x j (by omega)) (hbg x (i - j) (by omega)) (norm_nonneg _) (by positivity)
      _ = Cf * Cg * (1 + ‖x‖) ^ (qf + qg) := by rw [pow_add]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hc : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) = 2 ^ i := by exact_mod_cast Nat.sum_range_choose i
  rw [hc]
  have h4 : (2 : ℝ) ^ i ≤ 4 := by
    calc (2 : ℝ) ^ i ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hi
      _ = 4 := by norm_num
  calc (2 : ℝ) ^ i * (Cf * Cg * (1 + ‖x‖) ^ (qf + qg)) ≤ 4 * (Cf * Cg * (1 + ‖x‖) ^ (qf + qg)) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by ring

theorem PG_add {f g : E → ℝ} (hf : PG f) (hg : PG g) : PG fun x => f x + g x := by
  obtain ⟨hf2, Cf, hCf, qf, hbf⟩ := hf
  obtain ⟨hg2, Cg, hCg, qg, hbg⟩ := hg
  refine ⟨hf2.add hg2, Cf + Cg, by positivity, qf + qg, fun x i hi => ?_⟩
  have hfg : (fun x => f x + g x) = f + g := rfl
  rw [hfg, iteratedFDeriv_add_apply (hf2.contDiffAt.of_le (by exact_mod_cast hi))
    (hg2.contDiffAt.of_le (by exact_mod_cast hi))]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add ((hbf x i hi).trans (mul_le_mul_of_nonneg_left (pow_mono_one_add x (by omega)) hCf))
    ((hbg x i hi).trans (mul_le_mul_of_nonneg_left (pow_mono_one_add x (by omega)) hCg))

theorem PG_const : PG fun _ : E => (0 : ℝ) :=
  PG_of_bounded contDiff_const le_rfl fun x i _ => by
    rw [iteratedFDeriv_fun_zero]; simp

theorem PG_sum {ι : Type} (s : Finset ι) {g : ι → E → ℝ} (hg : ∀ i ∈ s, PG (g i)) :
    PG fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PG_const (E := E))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact PG_add (hg a (Finset.mem_insert_self a s)) (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem PG_comp_clm {g : E → ℝ} (hg : PG g) (Z : E →L[ℝ] E) (hZ : ‖Z‖ ≤ 1) : PG (g ∘ Z) := by
  obtain ⟨hg2, C, hC, q, hb⟩ := hg
  refine ⟨hg2.comp Z.contDiff, C, hC, q, fun x i hi => ?_⟩
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right Z hg2 x (by exact_mod_cast hi)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ∏ _j : Fin i, ‖Z‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hZ
  have hZx : ‖Z x‖ ≤ ‖x‖ := (Z.le_opNorm x).trans (by nlinarith [norm_nonneg x])
  calc ‖iteratedFDeriv ℝ i g (Z x)‖ * ∏ _j : Fin i, ‖Z‖ ≤ ‖iteratedFDeriv ℝ i g (Z x)‖ * 1 :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ C * (1 + ‖Z x‖) ^ q := by rw [mul_one]; exact hb _ i hi
    _ ≤ C * (1 + ‖x‖) ^ q :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) q) hC

/-- A derivative `Y ↦ DR(Y)[h]` of a function with bounded derivatives of the orders one to three. -/
theorem PG_fderiv_apply {R : E → ℝ} (hR : ContDiff ℝ 3 R) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x, ∀ j < 3, ‖iteratedFDeriv ℝ (j + 1) R x‖ ≤ M) (h : E) :
    PG fun Y => fderiv ℝ R Y h := by
  have hD : ContDiff ℝ 2 (fderiv ℝ R) := hR.fderiv_right (m := 2) (by norm_num)
  refine PG_of_bounded (hD.clm_apply contDiff_const) (mul_nonneg (norm_nonneg h) hM) fun x i hi => ?_
  refine (norm_iteratedFDeriv_clm_apply_const (hD.contDiffAt (x := x)) (by exact_mod_cast hi)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (hb x i (by omega)) (norm_nonneg h)

section Flow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **M1 `InterpHyp` from the class `PG`** of every slice. -/
theorem interpHyp_of_PG (F : Flow K) (m : ℕ)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (hf : ∀ B, PG fun A => f A B) : InterpHyp F m f := by
  intro B
  set Z := YMFlow.Lib.Taylor.ztCLM N K.b (F.side m)
  have hfun : (fun A => f (zeroTree K.b A) B) = (fun A => f A B) ∘ Z :=
    funext fun A => by simp [Z, YMFlow.Lib.Taylor.ztCLM_apply]
  rw [hfun]
  obtain ⟨h2, C, -, q, hb⟩ := PG_comp_clm (hf B) Z (norm_zeroTreeL_le _ _)
  refine ⟨h2, C, q, fun A hA => ⟨?_, ?_, hb A 2 le_rfl⟩⟩
  · have h0 := hb A 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at h0
    have hZA : Z A = A := by rw [YMFlow.Lib.Taylor.ztCLM_apply, YMFlow.Lib.Graphs.zeroTree_eq_self hA]
    simpa [hZA] using h0
  · rw [← norm_iteratedFDeriv_one]
    exact hb A 1 (by norm_num)

/-- **`𝓜_𝓡 f` satisfies the hypothesis of the interpolation**, for `𝓡` with three continuous derivatives bounded
on the torus. -/
theorem interpHyp_MG (F : Flow K) (m : ℕ)
    {Γ : Link (Torus (F.side m)) → Link (Torus (F.side m)) → ℝ} (hΓ : CovPSDT N Γ)
    (hsym : ∀ e e', Γ e e' = Γ e' e) (J : Link (Torus (F.side m)) → Link (Torus (F.side (m + 1))) → ℝ)
    {P : MFam (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N} {d : ℕ} (hP : P.DegLE d)
    {R : Field (Torus (F.side m)) (Lie N) → ℝ} (hR : ContDiff ℝ 3 R) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x, ∀ j < 3, ‖iteratedFDeriv ℝ (j + 1) R x‖ ≤ M) :
    InterpHyp F m (MG Γ J (fun A' _ => R A') (M2.PolyBridge.polyFn P d)) := by
  refine interpHyp_of_PG F m _ fun B => ?_
  rw [MG_R_eq hΓ hsym J hP (hR.differentiable (by norm_num)) B]
  refine PG_sum Finset.univ fun k _ => PG_mul (PG_of_temperate (Function.HasTemperateGrowth.const _))
    (PG_mul (PG_of_temperate (temperate_evq _ _)) (PG_fderiv_apply hR hM hb _))

end Flow

end YMFlow.M2.Proofs.Polynomials
