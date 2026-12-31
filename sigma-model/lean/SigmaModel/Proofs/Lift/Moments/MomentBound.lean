module

public import SigmaModel.Proofs.Bg.Lp.Tools.LpTools

/-! The probability-space estimate for a twisted moment expansion, L4129–L4133. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.LiftMomentProof

noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem list_weight (l : List ℕ) : l.length ≤ (l.map (· + 1)).sum := by
  induction l with
  | nil => simp
  | cons h l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem correction_orders {l : List ℕ} {p : ℕ} (hw : (l.map (· + 1)).sum = p)
    (hd : ∃ h ∈ l, 0 < h) : l.length < p ∧ ∀ h ∈ l, h < p := by
  constructor
  · subst p
    induction l with
    | nil => simp at hd
    | cons h l ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      obtain ⟨j, hj, hjp⟩ := hd
      rcases List.mem_cons.mp hj with rfl | hj
      · have := list_weight l
        omega
      · have := ih ⟨j, hj, hjp⟩
        omega
  · intro h hh
    have hle := List.single_le_sum (l := l.map (· + 1))
      (fun _ _ => Nat.zero_le _) (h + 1) (List.mem_map_of_mem hh)
    omega

/-- Hölder for a nonempty list, at any common exponent at least the list length. -/
theorem list_holder {ι : Type} (l : List ι) (p : ℝ) (f : ι → Ω → ℝ)
    (hne : l ≠ []) (hlen : (l.length : ℝ) ≤ p)
    (hf : ∀ i ∈ l, MemLp (f i) (ENNReal.ofReal p) μ) :
    Integrable (fun ω => (l.map (fun i => f i ω)).prod) μ ∧
      lpNorm (fun ω => (l.map (fun i => f i ω)).prod) 1 μ ≤
        (l.map fun i => lpNorm (f i) (ENNReal.ofReal p) μ).prod := by
  classical
  have hk : 0 < l.length := List.length_pos_iff.mpr hne
  have hk' : 0 < (l.length : ℝ) := by exact_mod_cast hk
  have hm (i : Fin l.length) : MemLp (f (l.get i)) (ENNReal.ofReal (l.length : ℝ)) μ :=
    (hf _ (List.get_mem l i)).mono_exponent (ENNReal.ofReal_le_ofReal hlen)
  have hb (i : Fin l.length) :
      lpNorm (f (l.get i)) (ENNReal.ofReal (l.length : ℝ)) μ ≤
        lpNorm (f (l.get i)) (ENNReal.ofReal p) μ := by
    simp only [← toReal_eLpNorm]
    exact ENNReal.toReal_mono (hf _ (List.get_mem l i)).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hlen))
  have h := Bg.LpTools.proof.2.2.2.2.2 Ω (Fin l.length) μ Finset.univ
    (fun _ => (l.length : ℝ)) 1 (fun i => f (l.get i)) zero_lt_one
    (fun _ _ => hk') (by simp [hk'.ne']) (fun i _ => hm i)
  have he (g : ι → ℝ) : (l.map g).prod = ∏ i : Fin l.length, g (l.get i) := by
    rw [← List.prod_ofFn]
    change (l.map g).prod = (List.ofFn (g ∘ l.get)).prod
    rw [← List.map_ofFn, List.ofFn_get]
  have he' : (fun ω => (l.map (fun i => f i ω)).prod) =
      fun ω => ∏ i : Fin l.length, f (l.get i) ω := funext fun ω => he _
  rw [he', he]
  rw [ENNReal.ofReal_one] at h
  refine ⟨memLp_one_iff_integrable.mp h.1, h.2.trans ?_⟩
  exact Finset.prod_le_prod₀ (f := fun i => lpNorm (f (l.get i))
      (ENNReal.ofReal (l.length : ℝ)) μ) (fun _ _ => lpNorm_nonneg) (fun i _ => hb i)

private theorem prod_bound (l : List ℕ) (v : ℕ → ℝ) (M ε : ℝ)
    (hM : 1 ≤ M) (hε : 0 ≤ ε) (hle : ∀ h ∈ l, v h ≤ M)
    (hn : ∀ h ∈ l, 0 ≤ v h)
    (hsmall : ∀ h ∈ l, 0 < h → v h ≤ ε * M) :
    (l.map v).prod ≤ M ^ l.length ∧
      ((∃ h ∈ l, 0 < h) → (l.map v).prod ≤ ε * M ^ l.length) := by
  induction l with
  | nil => simp
  | cons h l ih =>
    have ha := hle h (by simp)
    have hb := hn h (by simp)
    obtain ⟨h1, h2⟩ := ih (fun j hj => hle j (by simp [hj]))
      (fun j hj => hn j (by simp [hj])) (fun j hj => hsmall j (by simp [hj]))
    have hp : 0 ≤ (l.map v).prod := List.prod_nonneg (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact hn j (by simp [hj]))
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    constructor
    · exact (mul_le_mul ha h1 hp (by linarith)).trans_eq (mul_comm _ _)
    · rintro ⟨j, hj, hjp⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · have hh := mul_le_mul (hsmall j (by simp) hjp) h1 hp (by positivity)
        exact hh.trans_eq (by ring)
      · have hh := mul_le_mul ha (h2 ⟨j, hj, hjp⟩) hp (by linarith)
        exact hh.trans_eq (by ring)

omit [IsProbabilityMeasure μ] in
private theorem lpNorm_pow_integral {p : ℕ} (hp : 0 < p) (he : Even p)
    {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal (p : ℝ)) μ) :
    lpNorm f (ENNReal.ofReal (p : ℝ)) μ ^ p = ∫ ω, f ω ^ p ∂μ := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hp.ne']) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp'.le, ← Real.rpow_natCast,
    ← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ hp'.ne', Real.rpow_one]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by
    change ‖f ω‖ ^ (p : ℝ) = f ω ^ p
    rw [Real.rpow_natCast, Real.norm_eq_abs, he.pow_abs]

/-- A scalar moment inequality with a single small factor in each correction. -/
theorem twisted_moment_bound (p : ℕ) (hp : 2 ≤ p) (he : Even p)
    (terms : List (ℤ × List ℕ))
    (hw : ∀ t ∈ terms, (t.2.map (· + 1)).sum = p ∧ ∃ h ∈ t.2, 0 < h)
    (K ε : ℝ) (hK : 1 ≤ K) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (F : ℕ → Ω → ℝ) (hf : ∀ h < p, MemLp (F h) (ENNReal.ofReal (p : ℝ)) μ)
    (hsmall : ∀ h, 0 < h → h < p → lpNorm (F h) (ENNReal.ofReal (p : ℝ)) μ ≤ K * ε)
    (hidentity : (∫ ω, (F 0 ω) ^ p ∂μ) +
      ∫ ω, (terms.map fun t => (t.1 : ℝ) * (t.2.map fun h => F h ω).prod).sum ∂μ = 0) :
    lpNorm (F 0) (ENNReal.ofReal (p : ℝ)) μ ≤
      (1 + (terms.map fun t => |(t.1 : ℝ)|).sum) * K ^ p * ε ^ (1 / (p : ℝ)) := by
  let x := lpNorm (F 0) (ENNReal.ofReal (p : ℝ)) μ
  let M := max K x
  let L := (terms.map fun t => |(t.1 : ℝ)|).sum
  have hx : 0 ≤ x := lpNorm_nonneg
  have hM : 1 ≤ M := hK.trans (le_max_left _ _)
  have hL : 0 ≤ L := List.sum_nonneg (by
    intro y hy
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
    exact abs_nonneg _)
  have hv (t : ℤ × List ℕ) (ht : t ∈ terms) :
      Integrable (fun ω => (t.1 : ℝ) * (t.2.map fun h => F h ω).prod) μ ∧
      ‖∫ ω, (t.1 : ℝ) * (t.2.map fun h => F h ω).prod ∂μ‖ ≤
        |(t.1 : ℝ)| * (ε * M ^ (p - 1)) := by
    obtain ⟨hl, hh⟩ := correction_orders (hw t ht).1 (hw t ht).2
    have hne : t.2 ≠ [] := by
      intro h
      simpa [h] using (hw t ht).2
    obtain ⟨hi, hb⟩ := list_holder μ t.2 p F hne (by exact_mod_cast hl.le)
      (fun h hm => hf h (hh h hm))
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul, norm_mul, Real.norm_eq_abs (t.1 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← lpNorm_one_eq_integral_norm hi.aestronglyMeasurable]
    refine hb.trans ?_
    have hlarge (h : ℕ) (hm : h ∈ t.2) :
        lpNorm (F h) (ENNReal.ofReal (p : ℝ)) μ ≤ M := by
      rcases Nat.eq_zero_or_pos h with rfl | hpos
      · exact le_max_right _ _
      · exact (hsmall h hpos (hh h hm)).trans
          ((mul_le_of_le_one_right (by linarith) hε1).trans (le_max_left _ _))
    have hsmall' (h : ℕ) (hm : h ∈ t.2) (hpos : 0 < h) :
        lpNorm (F h) (ENNReal.ofReal (p : ℝ)) μ ≤ ε * M := by
      calc
        _ ≤ K * ε := hsmall h hpos (hh h hm)
        _ = ε * K := mul_comm _ _
        _ ≤ ε * M := mul_le_mul_of_nonneg_left (le_max_left _ _) hε
    have hb' := (prod_bound t.2 (fun h => lpNorm (F h) (ENNReal.ofReal (p : ℝ)) μ)
      M ε hM hε hlarge (fun _ _ => lpNorm_nonneg) hsmall').2 (hw t ht).2
    exact hb'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by omega)) hε)
  have hs (ts : List (ℤ × List ℕ)) (ht : ∀ t ∈ ts, t ∈ terms) :
      Integrable (fun ω => (ts.map fun t => (t.1 : ℝ) * (t.2.map fun h => F h ω).prod).sum) μ ∧
      ‖∫ ω, (ts.map fun t => (t.1 : ℝ) * (t.2.map fun h => F h ω).prod).sum ∂μ‖ ≤
        (ts.map fun t => |(t.1 : ℝ)|).sum * (ε * M ^ (p - 1)) := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      obtain ⟨hi, hb⟩ := hv t (ht t (by simp))
      obtain ⟨hj, hc⟩ := ih fun u hu => ht u (by simp [hu])
      simp only [List.map_cons, List.sum_cons]
      refine ⟨hi.add hj, ?_⟩
      rw [integral_add hi hj, add_mul]
      exact (norm_add_le _ _).trans (add_le_add hb hc)
  have hpow : x ^ p ≤ L * (ε * M ^ (p - 1)) := by
    have hh := (hs terms (fun _ h => h)).2
    rw [← lpNorm_pow_integral μ (by omega : 0 < p) he (hf 0 (by omega))] at hidentity
    have hneg : (∫ ω, (terms.map fun t =>
        (t.1 : ℝ) * (t.2.map fun h => F h ω).prod).sum ∂μ) = -x ^ p := by
      linarith [hidentity]
    rw [hneg, norm_neg, Real.norm_of_nonneg (pow_nonneg hx _)] at hh
    exact hh
  let C := (1 + L) * K ^ p
  have hC : 1 ≤ C := by
    dsimp [C]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hK)
  have hεp : ε ≤ ε ^ (1 / (p : ℝ)) := by
    rcases eq_or_lt_of_le hε with rfl | hpos
    · exact Real.rpow_nonneg le_rfl _
    · calc
        ε = ε ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ε ^ (1 / (p : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hpos hε1 (by
          have : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
          exact (div_le_one (by positivity : (0 : ℝ) < p)).2 this)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  by_cases hKx : K ≤ x
  · have hx' : 0 < x := by linarith
    have hh : x ≤ L * ε := by
      rw [show M = x from max_eq_right hKx] at hpow
      have heq : x ^ p = x ^ (p - 1) * x := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      rw [heq] at hpow
      apply le_of_mul_le_mul_left _ (pow_pos hx' (p - 1))
      calc
        _ ≤ L * (ε * x ^ (p - 1)) := hpow
        _ = _ := by ring
    change x ≤ C * ε ^ (1 / (p : ℝ))
    have hLC : L ≤ C := by
      dsimp [C]
      nlinarith [one_le_pow₀ hK (n := p)]
    exact hh.trans (mul_le_mul hLC hεp hε (by positivity : 0 ≤ C))
  · have hh : x ^ p ≤ C * ε := by
      rw [show M = K from max_eq_left (le_of_not_ge hKx)] at hpow
      refine hpow.trans ?_
      have hkp : K ^ (p - 1) ≤ K ^ p := pow_le_pow_right₀ hK (by omega)
      dsimp [C]
      nlinarith only [mul_le_mul_of_nonneg_left hkp (mul_nonneg hL hε),
        mul_nonneg (pow_nonneg (by linarith : 0 ≤ K) p) hε]
    have hcp : C ≤ C ^ p := by
      simpa using pow_le_pow_right₀ hC (show 1 ≤ p by omega)
    apply (pow_le_pow_iff_left₀ hx (by positivity) (by omega : p ≠ 0)).mp
    calc
      x ^ p ≤ C * ε := hh
      _ ≤ C ^ p * ε := mul_le_mul_of_nonneg_right hcp hε
      _ = (C * ε ^ (1 / (p : ℝ))) ^ p := by
        rw [mul_pow C]
        have heq : (ε ^ (1 / (p : ℝ))) ^ p = ε := by
          rw [← Real.rpow_natCast (ε ^ (1 / (p : ℝ))) p, ← Real.rpow_mul hε,
            div_mul_cancel₀ _ hp'.ne', Real.rpow_one]
        rw [heq]

end
end SigmaModel.LiftMomentProof


