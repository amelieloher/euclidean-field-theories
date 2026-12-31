module

public import Phi44.Statements.Foundations.P1b.Gradient
public import Phi44.Statements.S1314.InfVol
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! # The finite-length symbol expansion

Signed coordinate permutations force the quadratic Taylor term in (e.nuR),
paper line 224, to be a multiple of the squared Euclidean norm.
-/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs

private abbrev Momentum := Fin 4 → ℝ

private theorem series_invariant {f : Momentum → ℝ}
    {S : FormalMultilinearSeries ℝ Momentum ℝ} (hS : HasFPowerSeriesAt f S 0)
    (u : Momentum →L[ℝ] Momentum) (hu : ∀ p, f (u p) = f p) (n : ℕ) (p : Momentum) :
    S n (fun _ => u p) = S n (fun _ => p) := by
  have hc : HasFPowerSeriesAt (f ∘ u) (S.compContinuousLinearMap u) 0 :=
    (show HasFPowerSeriesAt f S (u 0) by rw [map_zero]; exact hS).compContinuousLinearMap
  have hz : HasFPowerSeriesAt (0 : Momentum → ℝ) (S.compContinuousLinearMap u - S) 0 := by
    refine (hc.sub hS).congr ?_
    exact Eventually.of_forall fun x => by simp [Function.comp_apply, hu]
  exact sub_eq_zero.mp (hz.apply_eq_zero n p)

private theorem norm_le_euclidNorm (p : Momentum) : ‖p‖ ≤ euclidNorm p := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro i
  change ‖p i‖ ≤ Real.sqrt (∑ j, p j ^ 2)
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)

private theorem euclidNorm_sq (p : Momentum) : euclidNorm p ^ 2 = ∑ i, p i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (p i))

/-- The diagonal of a bilinear form determines its symmetric part by polarization. -/
private theorem quadratic_isotropic (Q : Momentum [×2]→L[ℝ] ℝ)
    (hQ : ∀ (σ : Equiv.Perm (Fin 4)) (s : Momentum), (∀ k, s k = 1 ∨ s k = -1) →
      ∀ p : Momentum, Q (fun _ => fun k => s k * p (σ k)) = Q (fun _ => p)) :
    ∃ a : ℝ, ∀ p : Momentum, Q (fun _ => p) = a * euclidNorm p ^ 2 := by
  classical
  let B : Momentum →L[ℝ] Momentum →L[ℝ] ℝ :=
    (continuousMultilinearCurryFin1 ℝ Momentum ℝ).toLinearIsometry.toContinuousLinearMap.comp Q.curryLeft
  have hB (x y : Momentum) : B x y = Q (Fin.cons x (fun _ => y)) := by
    change continuousMultilinearCurryFin1 ℝ Momentum ℝ (Q.curryLeft x) y = _
    rw [continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply]
    congr 1
  have diag (x : Momentum) : B x x = Q (fun _ => x) := by
    rw [hB]
    congr 1
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  let D := B + B.flip
  have symm (x y : Momentum) : D x y = B x y + B y x := rfl
  let e (i : Fin 4) : Momentum := Pi.single i 1
  have basis_sum (x : Momentum) : (∑ i, x i • e i) = x := by
    funext k
    simp [e, Finset.sum_apply, Pi.single_apply]
  have equal_diag (i : Fin 4) : B (e i) (e i) = B (e 0) (e 0) := by
    have swap_basis : (fun k => (1 : ℝ) * e 0 ((Equiv.swap i 0) k)) = e i := by
      funext k
      have hk : (Equiv.swap i 0) k = 0 ↔ k = i := by
        calc
          (Equiv.swap i 0) k = 0 ↔ (Equiv.swap i 0) k = (Equiv.swap i 0) i := by
            rw [Equiv.swap_apply_left]
          _ ↔ k = i := (Equiv.swap i 0).injective.eq_iff
      simp only [e, one_mul, Pi.single_apply, hk]
    have he := hQ (Equiv.swap i 0) 1 (fun _ => Or.inl rfl) (e 0)
    change Q (fun _ => fun k => (1 : ℝ) * e 0 ((Equiv.swap i 0) k)) = _ at he
    rw [diag, diag]
    exact (congrArg (fun x : Momentum => Q (fun _ => x)) swap_basis.symm).trans he
  have off_diag (i j : Fin 4) (hij : i ≠ j) : D (e i) (e j) = 0 := by
    let s (k : Fin 4) : ℝ := if k = i then -1 else 1
    have hs (k : Fin 4) : s k = 1 ∨ s k = -1 := by
      by_cases h : k = i <;> simp [s, h]
    have flip_i : (fun k => s k * (e i + e j) k) = -e i + e j := by
      funext k
      by_cases h : k = i
      · subst k
        simp [s, e, hij]
      · simp [s, e, Pi.single_apply, h]
    have hinv := hQ (Equiv.refl _) s hs (e i + e j)
    change Q (fun _ => fun k => s k * (e i + e j) k) = _ at hinv
    rw [flip_i, ← diag, ← diag] at hinv
    simp only [map_add, map_neg, add_apply, neg_apply] at hinv
    rw [symm]
    linarith only [hinv]
  refine ⟨B (e 0) (e 0), fun p => ?_⟩
  have hd : D p p = ∑ i, p i ^ 2 * D (e i) (e i) := by
    conv_lhs => rw [← basis_sum p]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ hji
      rw [off_diag j i hji]
      simp
    · simp
  rw [← diag, euclidNorm_sq]
  simp only [symm, equal_diag, ← Finset.sum_mul] at hd
  have hd' : B p p + B p p =
      2 * (B (e 0) (e 0) * ∑ i, p i ^ 2) := hd.trans (by ring)
  linarith only [hd']

/-- The order-four Taylor estimate on the momentum space of (e.nuR). -/
private theorem real_expansion {f : Momentum → ℝ} (hf : AnalyticAt ℝ f 0)
    (hsym : ∀ (σ : Equiv.Perm (Fin 4)) (s : Momentum), (∀ k, s k = 1 ∨ s k = -1) →
      ∀ p : Momentum, f (fun k => s k * p (σ k)) = f p) :
    ∃ a C δ : ℝ, 0 < δ ∧ ∀ p : Momentum, euclidNorm p < δ →
      ‖f p - (f 0 + a * euclidNorm p ^ 2)‖ ≤ C * euclidNorm p ^ 4 := by
  obtain ⟨S, hS⟩ := hf
  have invariant (σ : Equiv.Perm (Fin 4)) (s : Momentum) (hs : ∀ k, s k = 1 ∨ s k = -1)
      (n : ℕ) (p : Momentum) :
      S n (fun _ => fun k => s k * p (σ k)) = S n (fun _ => p) := by
    let u : Momentum →L[ℝ] Momentum :=
      ContinuousLinearMap.pi fun k => s k • ContinuousLinearMap.proj (σ k)
    have hu (x : Momentum) : u x = fun k => s k * x (σ k) := by
      funext k
      simp only [u, ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]
    rw [← hu]
    exact series_invariant hS u (fun x => by rw [hu]; exact hsym σ s hs x) n p
  have odd_zero (n : ℕ) (hn : (-1 : ℝ) ^ n = -1) (p : Momentum) :
      S n (fun _ => p) = 0 := by
    have hneg : S n (fun _ => -p) = S n (fun _ => p) := by
      have he : (fun k => (-1 : ℝ) * p ((Equiv.refl _) k)) = -p := by
        funext k
        simp only [Equiv.refl_apply, neg_mul, one_mul, Pi.neg_apply]
      exact (congrArg (fun x : Momentum => S n (fun _ => x)) he.symm).trans
        (invariant (Equiv.refl _) (fun _ => -1) (fun _ => Or.inr rfl) n p)
    have hsmul := (S n).map_smul_univ (fun _ => (-1 : ℝ)) (fun _ => p)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hn, neg_smul, one_smul,
      smul_eq_mul, neg_one_mul] at hsmul
    rw [hneg] at hsmul
    linarith only [hsmul]
  obtain ⟨a, ha⟩ := quadratic_isotropic (S 2) (fun σ s hs => invariant σ s hs 2)
  have hpartial (p : Momentum) : S.partialSum 4 p = f 0 + a * euclidNorm p ^ 2 := by
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, hS.coeff_zero, odd_zero 1 (by norm_num), ha, odd_zero 3 (by norm_num), add_zero]
  have hO := hS.isBigO_sub_partialSum_pow 4
  simp only [zero_add, hpartial] at hO
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp hC
  refine ⟨a, max C 0, δ, hδ, fun p hp => ?_⟩
  have hp' : dist p 0 < δ := by rw [dist_zero_right]; exact (norm_le_euclidNorm p).trans_lt hp
  have hpow : ‖p‖ ^ 4 ≤ euclidNorm p ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_euclidNorm p) 4
  have hbound' := hbound hp'
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hbound'
  exact hbound'.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg _) _)).trans
    (mul_le_mul_of_nonneg_left hpow (le_max_right C 0)))

private theorem quadratic_quotient_limit {f : Momentum → ℂ} {a : ℂ} {C δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ p : Momentum, euclidNorm p < δ →
      ‖f p - (f 0 + a * (euclidNorm p : ℂ) ^ 2)‖ ≤ C * euclidNorm p ^ 4) :
    Tendsto (fun p => (f p - f 0) / (euclidNorm p : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 a) := by
  let q (p : Momentum) := (f p - f 0) / (euclidNorm p : ℂ) ^ 2
  have hc : Continuous euclidNorm := by
    change Continuous (fun p : Momentum => Real.sqrt (∑ i, p i ^ 2))
    fun_prop
  have hzero : euclidNorm (0 : Momentum) = 0 := by
    change Real.sqrt (∑ i : Fin 4, ((0 : Momentum) i) ^ 2) = 0
    simp
  have hnear : ∀ᶠ p in 𝓝[≠] (0 : Momentum), euclidNorm p < δ :=
    mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt hc continuous_const).mem_nhds (show euclidNorm 0 < δ by rwa [hzero]))
  have hnonzero : ∀ᶠ p in 𝓝[≠] (0 : Momentum), p ≠ 0 := self_mem_nhdsWithin
  have hup : Tendsto (fun p => C * euclidNorm p ^ 2) (𝓝[≠] (0 : Momentum)) (𝓝 0) := by
    have hh : Continuous (fun p => C * euclidNorm p ^ 2) := continuous_const.mul (hc.pow 2)
    simpa only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] using
      hh.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : Momentum) ≤ 𝓝 0)
  have hdiff : Tendsto (fun p => q p - a) (𝓝[≠] (0 : Momentum)) (𝓝 0) := by
    apply squeeze_zero_norm' _ hup
    filter_upwards [hnear, hnonzero] with p hp hp0
    have hnorm := (norm_pos_iff.mpr hp0).trans_le (norm_le_euclidNorm p)
    have hden : (euclidNorm p : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hnorm.ne')
    have hq : q p - a = (f p - (f 0 + a * (euclidNorm p : ℂ) ^ 2)) / (euclidNorm p : ℂ) ^ 2 := by
      dsimp only [q]
      apply (eq_div_iff hden).2
      rw [sub_mul, div_mul_cancel₀ _ hden]
      ring
    rw [hq, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hnorm.le,
      div_le_iff₀ (pow_pos hnorm 2)]
    convert hbound p hp using 1
    ring
  simpa only [sub_add_cancel, zero_add] using hdiff.add
    (tendsto_const_nhds : Tendsto (fun _ : Momentum => a) (𝓝[≠] 0) (𝓝 a))

/-- The well-defined symbol and lattice symmetries of Lemma 13.8 give (e.nuR). -/
public theorem criticalSymbolExpansion_of (h : Phi44.Analyticity.Stmt) :
    Phi44.CriticalSymbolExpansion.Stmt := by
  obtain ⟨c, _, hg⟩ := h
  obtain ⟨g₀, hg₀, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
  refine ⟨g₀, hg₀, fun g hg' Ω _ P _ ξ φ hφ R hR => ?_⟩
  obtain ⟨hwd, _, hana, hsym⟩ := hsmall hg' Ω P ξ φ hφ R hR
  refine ⟨hwd, ?_⟩
  let f := dynSymbol φ P R
  have hreal (p : Momentum) : ((f p).re : ℂ) = f p := by
    have him : (f p).im = 0 := by
      change ((dynSymbolInv φ P R p)⁻¹).im = 0
      rw [Complex.inv_im, (hwd.inv_real_pos p).1, neg_zero, zero_div]
    exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, him])
  obtain ⟨a, C, δ, hδ, hbound⟩ := real_expansion (hana 0 (Set.mem_univ _))
    (fun σ s hs p => congrArg Complex.re (hsym σ s hs p))
  have hb (p : Momentum) (hp : euclidNorm p < δ) :
      ‖f p - (f 0 + (a : ℂ) * (euclidNorm p : ℂ) ^ 2)‖ ≤ C * euclidNorm p ^ 4 := by
    rw [← hreal p, ← hreal 0, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real]
    exact hbound p hp
  have ha : dynStiffnessAt φ P R = (a : ℂ) :=
    tendsto_nhds_unique hwd.tendsto_stiffnessAt (quadratic_quotient_limit hδ hb)
  have hm : (dynMobilityAt φ P R)⁻¹ * ((R : ℂ) ^ 2)⁻¹ = f 0 := by
    change (((R : ℂ) ^ 2 * f 0)⁻¹)⁻¹ * ((R : ℂ) ^ 2)⁻¹ = f 0
    have hR' : (R : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hR.ne')
    rw [inv_inv, mul_comm ((R : ℂ) ^ 2), mul_assoc, mul_inv_cancel₀ hR', mul_one]
  exact ⟨C, δ, hδ, fun p hp => by rw [hm, ha]; exact hb p hp⟩

end Phi44.Proofs
